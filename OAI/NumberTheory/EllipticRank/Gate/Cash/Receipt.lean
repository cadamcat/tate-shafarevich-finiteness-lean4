-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Ramp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}

open scoped BigOperators

variable {R : Inv.Roll}

/-- A cash problem. Only the projected noise used by the objective matters. -/
structure Receipt (t : Theater) (r : Shard) (R : Inv.Roll) where
  src : Shape (t.g r)
  dst : R.Ω → Shape (t.g r)
  beam (i) : src.Sig →+ (dst i).Sig
  mist (i) : Deck t.P.flow (dst i).Label

namespace Receipt
variable (q : Receipt t r R)

abbrev Entry := Pile t r q.src

abbrev rays (i) : q.src.Label →+ (q.dst i).Label := along (q.beam i)

abbrev ray (i) (x : q.Entry) := q.mist i + x.pile.map (q.rays i)

/-- Test entropy at roll i. -/
def ask (i) (x : q.Entry) := (q.ray i x).ent / t.E r

lemma ask_nn (i) (x) : 0 ≤ q.ask i x :=
  div_nonneg (Deck.ent_nonneg ..) (t.E_pos r).le

/-- Roll average. -/
def toll (x : q.Entry) := 𝔼 i, q.ask i x

lemma toll_nn (x) : 0 ≤ q.toll x := Finset.expect_nonneg (fun i _ => q.ask_nn i x)

/-- Unperturbed score. -/
def score (x : q.Entry) :=
  -x.ht + t.I.L * x.e - 2*t.I.L * q.toll x

/-- Perturbed score. -/
def merit (x : q.Entry) := q.score x - t.I.dust^8 * x.ramp

lemma merit_le_score (x) : q.merit x ≤ q.score x :=
  sub_le_self _ (mul_nonneg (by positivity) x.ramp_nn)

lemma score_le (C : t.Rolling) (x) : q.score x ≤ t.I.L * q.src.vol - x.ht := by
  unfold score
  have h := mul_le_mul_of_nonneg_left (C.cap x) (show 0 ≤ t.I.L by (set_option backward.isDefEq.respectTransparency false in
                                                                    let qq2 := t.I.L
                                                                    let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                    have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq6 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                    have qq7 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                      (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq4 (@Cash.Proof.hpos ℝ qq3
                                                                      (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq5 qq6
                                                                    have qq8 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                    have qq10 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) qq8 qq9
                                                                    have qq11 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                    have qq12 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq13 := Cash.L.assemble _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.hpos ℝ qq3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨15625, 0, 0⟩) rfl) qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                                                    let qq14 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                                                                    have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) qq15
                                                                    have qq17 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
                                                                    have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq16 qq17
                                                                    have qq20 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq22 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                                                    have qq23 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) qq21 qq22
                                                                    have qq24 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                    have qq25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 1000000) qq24
                                                                    have qq26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq2) qq25 (@Cash.Proof.ajs ℝ _ _ _)
                                                                    have qq27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq26 (And.left (Dial.pay t.toDial))
                                                                    have qq28 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                    have qq29 := Cash.Proof.both _ _ _ _ _ _ _ qq28 qq15 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                    have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq3 qq14) (@Eq.refl Bool true)
                                                                    have qq32 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq14)
                                                                    have qq33 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq32) (Cash.L.negD _ _ 5 qq29
                                                                      (Cash.L.packD _ _ qq27))
                                                                    have qq34 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have qq35 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                    have qq36 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq14) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                      (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq14) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq34 qq35 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                    have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                                    have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq14) rfl
                                                                    let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
                                                                    have qq40 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq39
                                                                    have qq41 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq37 qq38 qq40) (Cash.L.negD _ _ _ qq36 qq33)
                                                                    have qq42 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have qq43 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                    let qq44 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
                                                                    have qq45 := @Cash.Proof.cLeaf ℝ qq3 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have qq46 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq45 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                    have qq47 := Cash.Proof.both _ _ _ _ _ _ _ qq42 qq46 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                                    have qq48 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                      (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44)))
                                                                    have qq50 := fun (qq1 : ¬0 ≤ qq2) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (Cash.Proof.negLE _ _ _ qq1) :);
                                                                      (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq13 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                                         (@Cash.Proof.azl ℝ _ _)) 2 _ _ 7 (Cash.L.negD _ _ 1 qq20 (Cash.L.packD _ _ qq19)) qq23 qq41 (Cash.L.negD _ _ _ qq47 qq48) rfl :)
                                                                    exact Classical.byContradiction qq50))
  linarith only [h,mul_nonneg (show 0 ≤ 2*t.I.L by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                    have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq6 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                    have qq7 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                      (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq4 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3
                                                      (⟨2, 0, 0⟩) rfl) qq5 qq6
                                                    have qq8 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                    have qq10 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) qq8 qq9
                                                    have qq11 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                    have qq12 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq13 := Cash.L.assemble _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.hpos ℝ qq3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨15625, 0, 0⟩) rfl) qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                                    have qq14 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                                    have qq15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq14 (@Eq.refl Bool true)
                                                    have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq15
                                                    have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.azl ℝ _ _)
                                                    have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                                    have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq21 (@Eq.refl Bool true)
                                                    have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq25 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                                    have qq26 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) qq24 qq25
                                                    have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                    have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 1000000) qq27
                                                    have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq28 (@Cash.Proof.ajs ℝ _ _ _)
                                                    have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 (And.left (Dial.pay t.toDial))
                                                    have qq31 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                    have qq32 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                    have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq21 rfl
                                                    have qq36 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                                    have qq37 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 qq36) (Cash.L.negD _ _ 5 qq33 (Cash.L.packD _ _ qq30))
                                                    have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq39 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                    have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                    have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                    have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                                    have qq43 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                                    have qq44 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq43) (Cash.L.negD _ _ _ qq40 qq37)
                                                    have qq45 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have qq46 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                    have qq47 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                    have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                    have qq50 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                                      (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                      (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
                                                    have qq52 := fun (qq1 : ¬0 ≤ 2 * t.I.L) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq23 := (Cash.L.posScaleD _ _ _ 2
                                                      (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq22 (Cash.L.negD _ _ 1 qq20 (Cash.L.packD _ _ qq19)) :);
                                                      (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq13 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                         (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq23 qq26 qq44 (Cash.L.negD _ _ _ qq49 qq50) rfl :)
                                                    exact Classical.byContradiction qq52)) (q.toll_nn x)]

set_option maxHeartbeats 4000000 in
lemma score_merit (C : t.Rolling) (small : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.merit x + t.I.dust^5 := by
  suffices h : t.I.dust^8 * x.ramp ≤ t.I.dust^5 by
    unfold merit
    linarith only [h]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := t.toDial
   let qq3 := qq2.I
   let qq4 := Inv.Scale.dust qq3 ^ 8
   let qq5 := Inv.Scale.dust qq3 ^ 5
   let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol q.src) 1 Cash.Proof.eps)
   let qq9 := Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps
   let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
   let qq11 := Inv.Scale.H qq3
   let qq12 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps))) 1 Cash.Proof.eps
   let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pile.e x) 1 Cash.Proof.eps)
   let qq17 : ℝ := Nat.cast qq2.N
   let qq18 := Cash.Proof.pre qq17 1 Cash.Proof.eps
   let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
   let qq21 : ℝ := Nat.cast qq3.G
   let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 10000 Cash.Proof.eps)
   let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 5000 Cash.Proof.eps)
   let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 2500 Cash.Proof.eps)
   let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 1250 Cash.Proof.eps)
   let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 625 Cash.Proof.eps)
   let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 624 Cash.Proof.eps)
   let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 156 Cash.Proof.eps)
   let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 78 Cash.Proof.eps)
   let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 39 Cash.Proof.eps)
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 38 Cash.Proof.eps)
   let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 19 Cash.Proof.eps)
   let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 18 Cash.Proof.eps)
   let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 9 Cash.Proof.eps)
   let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 8 Cash.Proof.eps)
   let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 4 Cash.Proof.eps)
   let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 2 Cash.Proof.eps)
   let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 1 Cash.Proof.eps)
   let qq57 := qq3.L
   let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 32 Cash.Proof.eps)
   let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 16 Cash.Proof.eps)
   let qq63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 4 Cash.Proof.eps)
   let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 2 Cash.Proof.eps)
   let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 1 Cash.Proof.eps)
   have qq68 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have qq69 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq70 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq71 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq68 (@Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) qq69 qq70
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq73 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq74 := Cash.L.assemble _ _ _ _ _ _ qq71 qq71 (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) qq72 qq73
   have qq75 := Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq76 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq77 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have qq78 := Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq79 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq80 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq77 (@Cash.Proof.hpos ℝ qq7 (⟨25, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨5, 0, 0⟩) rfl) qq78 qq79
   have qq81 := Cash.L.assemble _ _ _ _ _ _ qq80 qq80 (@Cash.Proof.hpos ℝ qq7 (⟨125, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨125, 0, 0⟩) rfl) qq75 qq76
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq83 := Cash.L.assemble _ _ _ _ _ _ qq74 qq81 (@Cash.Proof.hpos ℝ qq7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq82 (@Cash.Proof.aj ℝ _ _ _)
   have qq84 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have qq85 := Cash.Proof.left0 _ _ _ _ _ qq84 (@Cash.Proof.azl ℝ qq7 qq67)
   have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq87 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
   have qq88 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq86 qq87
   have qq89 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have qq90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq7 1000000) qq89
   have qq91 := @Cash.Proof.ajs ℝ qq7 qq67 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have qq92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq57) qq90 qq91
   have qq93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq92 (And.left (Dial.pay qq2))
   have qq94 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq57 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq84 qq94 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq97 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre qq57 1 Cash.Proof.eps)
   have qq98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq97 (@Eq.refl Bool true)
   have qq99 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre qq57 1 Cash.Proof.eps))
   have qq100 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq96 qq98 qq99) (Cash.L.negD _ _ 5 qq95 (Cash.L.packD _ _ qq93))
   have qq101 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq102 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq57 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have qq103 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq102 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq105 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq67
   have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq97 rfl
   have qq107 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq104 qq106 qq105) (Cash.L.negD _ _ _ qq103 qq100)
   have qq108 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq109 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq108 qq109 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq111 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps))
   let qq112 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq114 := fun (qq66 : Cash.L.D qq67 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) qq83 qq85 (Cash.Proof.left1 _ _ _ _ _ qq110 qq111) _ _ _ _ qq66 qq88 qq107 (@Cash.L.topD ℝ qq7 qq112)
     (@Eq.refl Bool true)
   have qq116 := fun (qq64 : Cash.L.D qq65 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq57 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq114)
     (Cash.L.refute _ _ qq114) qq64 rfl
   have qq118 := fun (qq62 : Cash.L.D qq63 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq57 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq116)
     (Cash.L.refute _ _ qq116) qq62 rfl
   have qq120 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq57 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq118) (Cash.L.refute _ _ qq118) qq61 rfl
   have qq122 := fun (qq59 : Cash.L.D qq60 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq57 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq120)
     (Cash.L.refute _ _ qq120) qq59 rfl
   have qq124 := fun (qq56 : Cash.L.D qq58 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq57 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq122)
     (Cash.L.refute _ _ qq122) qq56 rfl
   have qq125 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq57)
   have qq126 := Cash.Proof.preB qq57 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
   have qq128 := Cash.Proof.preB qq57 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq128 rfl
   have qq130 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq125 qq127) qq129
   have qq131 := Cash.Proof.preB qq57 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 rfl
   have qq133 := Cash.Proof.preB qq57 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq133 rfl
   have qq135 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq130 qq132) qq134
   have qq136 := Cash.Proof.preB qq57 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq136 rfl
   have qq138 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq57 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq139 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq135 qq137) qq138
   have qq140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq21) qq139 (@Cash.Proof.ajs ℝ _ qq55 _)
   have qq141 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq140 (And.left (And.right (Dial.pay qq2)))
   have qq142 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq57 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq143 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq21 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq144 := Cash.Proof.both _ _ _ _ _ _ _ qq142 qq143 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq145 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq21 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq146 := Cash.Proof.both _ _ _ _ _ _ _ qq138 qq145 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq147 := Cash.L.negD _ _ 6 qq146 (Cash.L.negD _ _ 5 qq144 (Cash.L.packD _ _ qq141))
   have qq148 := Cash.Proof.left0 _ _ _ _ _ qq142 (@Cash.Proof.azl ℝ qq7 qq55)
   let qq149 := Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps
   have qq150 := @Cash.Proof.cLeaf ℝ qq7 qq149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq151 := Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps
   let qq152 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq151
   have qq153 := Cash.Proof.left1 _ _ _ _ _ qq150 (@Cash.Proof.azr ℝ qq7 qq152)
   let qq154 := Cash.Proof.node qq152 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq149)
   have qq156 := fun (qq54 : Cash.L.D qq55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58) qq148 qq153 _ _ 5 _ qq54
     (Cash.L.refute _ _ qq124) qq147 (@Cash.L.topD ℝ qq7 qq154) (@Eq.refl Bool true)
   have qq158 := fun (qq52 : Cash.L.D qq53 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq156)
     (Cash.L.refute _ _ qq156) qq52 rfl
   have qq160 := fun (qq50 : Cash.L.D qq51 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq158)
     (Cash.L.refute _ _ qq158) qq50 rfl
   have qq162 := fun (qq48 : Cash.L.D qq49 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq160)
     (Cash.L.refute _ _ qq160) qq48 rfl
   have qq164 := fun (qq46 : Cash.L.D qq47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq162)
     (Cash.L.refute _ _ qq156) qq46 rfl
   have qq166 := fun (qq44 : Cash.L.D qq45 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq164)
     (Cash.L.refute _ _ qq164) qq44 rfl
   have qq168 := fun (qq42 : Cash.L.D qq43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq166)
     (Cash.L.refute _ _ qq156) qq42 rfl
   have qq170 := fun (qq40 : Cash.L.D qq41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq168)
     (Cash.L.refute _ _ qq168) qq40 rfl
   have qq172 := fun (qq38 : Cash.L.D qq39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq170)
     (Cash.L.refute _ _ qq156) qq38 rfl
   have qq174 := fun (qq36 : Cash.L.D qq37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq172)
     (Cash.L.refute _ _ qq172) qq36 rfl
   have qq176 := fun (qq34 : Cash.L.D qq35 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq174)
     (Cash.L.refute _ _ qq174) qq34 rfl
   have qq178 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 156 156
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq176) (Cash.L.refute _ _ qq176) qq33 rfl
   have qq180 := fun (qq31 : Cash.L.D qq32 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq178)
     (Cash.L.refute _ _ qq178) qq31 rfl
   have qq182 := fun (qq29 : Cash.L.D qq30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq180)
     (Cash.L.refute _ _ qq156) qq29 rfl
   have qq184 := fun (qq27 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq182)
     (Cash.L.refute _ _ qq182) qq27 rfl
   have qq186 := fun (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq184)
     (Cash.L.refute _ _ qq184) qq25 rfl
   have qq188 := fun (qq23 : Cash.L.D qq24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq186)
     (Cash.L.refute _ _ qq186) qq23 rfl
   have qq190 := fun (qq20 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq21 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq188)
     (Cash.L.refute _ _ qq188) qq20 rfl
   have qq191 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq21)
   have qq192 := Cash.Proof.preB qq21 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq192 rfl
   have qq194 := Cash.Proof.preB qq21 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq194 rfl
   have qq196 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq191 qq193) qq195
   have qq197 := Cash.Proof.preB qq21 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq197 rfl
   have qq199 := Cash.Proof.preB qq21 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq199 rfl
   have qq201 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq196 qq198) (@Cash.Proof.normAtom ℝ qq7 qq21) qq200
   have qq202 := Cash.Proof.preB qq21 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq202 rfl
   have qq204 := Cash.Proof.preB qq21 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 rfl
   have qq206 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq201 qq203) (@Cash.Proof.normAtom ℝ qq7 qq21) qq205
   have qq207 := Cash.Proof.preB qq21 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq207 rfl
   have qq209 := Cash.Proof.preB qq21 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
   have qq211 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq206 qq208) (@Cash.Proof.normAtom ℝ qq7 qq21) qq210
   have qq212 := Cash.Proof.preB qq21 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq212 rfl
   have qq214 := Cash.Proof.preB qq21 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
   have qq216 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq211 qq213) qq215
   have qq217 := Cash.Proof.preB qq21 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq217 rfl
   have qq219 := Cash.Proof.preB qq21 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
   have qq221 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq216 qq218) qq220
   have qq222 := Cash.Proof.preB qq21 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
   have qq224 := Cash.Proof.powSucc _ _ _ _ _ qq221 (@Cash.Proof.normAtom ℝ qq7 qq21) qq223
   have qq225 := Cash.Proof.preB qq21 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq225 rfl
   have qq227 := Cash.Proof.preB qq21 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq227 rfl
   have qq229 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq224 qq226) qq228
   have qq230 := Cash.Proof.preB qq21 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq230 rfl
   have qq232 := Cash.Proof.preB qq21 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 rfl
   have qq234 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq229 qq231) qq233
   have qq235 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq21 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq236 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq17) (Cash.Proof.normNeg _ _ _ qq234 qq235) (@Cash.Proof.ajs ℝ _ qq19 _)
   have qq237 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
   have qq238 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq236 qq237
   have qq239 := @Cash.Proof.cLeaf ℝ qq7 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq240 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq21 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq241 := Cash.Proof.both _ _ _ _ _ _ _ qq240 qq239 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq242 := @Cash.Proof.cLeaf ℝ qq7 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq243 := Cash.Proof.left1 _ _ _ _ _ qq242 (@Cash.Proof.azr ℝ qq7 qq22)
   let qq244 := Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps
   have qq245 := @Cash.Proof.cLeaf ℝ qq7 qq244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq246 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
   have qq247 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq246)
   have qq248 := @Cash.Proof.cLeaf ℝ qq7 qq244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq249 := @Cash.Proof.cLeaf ℝ qq7 qq246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq250 := Cash.Proof.both _ _ _ _ _ _ _ qq248 qq249 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq251 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq244
   let qq252 := Cash.Proof.node qq251 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq246)
   have qq253 := Cash.L.negD _ _ _ qq250 (@Cash.L.topD ℝ qq7 qq252)
   have qq255 := fun (qq16 : Cash.L.D qq19 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq243
     (Cash.Proof.left0 _ _ _ _ _ qq245 qq247) _ _ 6 7 (Cash.L.refute _ _ qq190) qq16 (Cash.L.negD _ _ 5 qq241 (Cash.L.packD _ _ qq238)) qq253 (@Eq.refl Bool true)
   let qq257 := Cash.Proof.pre (Pile.e x) 1 qq18
   let qq258 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Pile.ramp x) 1 Cash.Proof.eps)
   have qq259 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq258
   let qq262 := qq11⁻¹
   let qq263 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 8 Cash.Proof.eps)
   have qq264 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq265 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Pile.ramp x)) qq264 (@Cash.Proof.azr ℝ qq7 qq258)
   have qq266 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq265 (@Pile.ramp_nn t r q.src x)
   let qq268 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 8 (Cash.Proof.pre (Pile.ramp x) 1 Cash.Proof.eps))
   have qq269 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq268
   let qq271 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 5 Cash.Proof.eps)
   have qq272 := Cash.Proof.preB qq262 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
   let qq275 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 1 Cash.Proof.eps)
   have qq277 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq278 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq11 qq11 _ qq275 (@Cash.Proof.normAtom ℝ _ qq11) (@Cash.Proof.normAtom ℝ _ qq11) (@Cash.Proof.normAtom ℝ _ qq262)) qq277 (@Cash.Proof.azr ℝ qq7 qq275)
   have qq283 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq11 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq284 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq11) qq283
   have qq285 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq11 1 Cash.Proof.eps))
   have qq286 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq7) qq284 qq285
   have qq289 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq277 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq7 qq2.n)
   have qq290 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
   have qq291 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq292 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast qq2.n)) qq291
   have qq293 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps))
   have qq294 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq11) qq292 qq293
   have qq295 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq294 (And.left (And.right qq290))
   have qq296 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq297 := Cash.Proof.both _ _ _ _ _ _ _ qq296 qq283 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq298 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps)
   have qq299 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq298
   have qq300 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq11) (@Cash.Proof.normAtom ℝ qq7 (Real.log qq11))
   have qq301 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq11 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq302 := Cash.Proof.left1 _ _ _ _ _ qq301 (@Cash.Proof.azr ℝ qq7 qq298)
   have qq303 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq304 := Cash.Proof.pre (Cash.L.Lg qq298) 1 Cash.Proof.eps
   have qq305 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304)
   have qq306 := @Cash.Proof.cLeaf ℝ qq7 qq304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq307 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq308 := Cash.Proof.both _ _ _ _ _ _ _ qq307 qq306 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq309 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)
   let qq310 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq304
   let qq311 := Cash.Proof.node qq309 qq310
   have qq312 := Cash.L.negD _ _ _ qq308 (@Cash.L.topD ℝ qq7 qq311)
   have qq314 := fun (qq288 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 1 Cash.Proof.eps)) 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq299 qq300 qq302 (Cash.Proof.left0 _ _ _ _ _ qq303 qq305) 5 _ 6 7
     (Cash.L.packD _ _ qq289) qq288 (Cash.L.negD _ _ 5 qq297 (Cash.L.packD _ _ qq295)) qq312 (@Eq.refl Bool true)
   have qq315 := Cash.L.negD _ _ _ qq283 (Cash.L.refute _ _ qq314)
   have qq317 := fun (qq282 : qq11 < 0) => have qq287 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq286 qq282 :); have qq316 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ qq287) qq315 :); (Cash.L.botD _ qq316 :)
   have qq319 := fun (qq274 : Cash.L.D qq275 2) => have qq281 := (fun (qq276 : 0 ≤ qq11⁻¹) => have qq279 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq278 qq276 :); have qq280 := (Cash.L.intersect _ 5 _
     (Cash.L.packD _ _ qq279) qq274 :); (Cash.L.botD _ qq280 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq7 qq11)) qq281 qq317 :)
   have qq320 := Cash.Proof.preB qq262 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq320 rfl
   have qq323 := fun (qq270 : Cash.L.D qq271 2) => Cash.L.Product.conflict _ _ _ qq321 5 _ _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq273)) (Cash.L.refute _ _ qq319) qq270 (@Eq.refl Bool true)
   have qq324 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq262)
   have qq325 := Cash.Proof.preB qq262 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq325 rfl
   have qq327 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq324 qq326) qq273
   have qq328 := Cash.Proof.preB qq262 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq328 rfl
   have qq330 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Pile.ramp x) 1 Cash.Proof.eps)
   have qq331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq262 _ _ _ 8 qq330) rfl
   have qq332 := Cash.Proof.normMul qq4 _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq327 qq329) (@Cash.Proof.normAtom ℝ qq7 (Pile.ramp x)) qq331
   have qq333 := Cash.Proof.powSucc _ _ _ _ _ qq327 (@Cash.Proof.normAtom ℝ qq7 qq262) qq321
   have qq334 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq262 5 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq335 := @Cash.Proof.aj ℝ qq7 qq268 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq262 5 Cash.Proof.eps))
   have qq336 := Cash.Proof.normSub _ _ _ _ _ qq332 (Cash.Proof.normNeg qq5 _ _ qq333 qq334) qq335
   have qq338 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq271
   have qq339 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq262 5 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq340 := Cash.Proof.left1 _ _ _ _ _ qq339 (@Cash.Proof.azr ℝ qq7 qq268)
   let qq341 := Cash.Proof.pre (Cash.L.Lg qq271) 1 Cash.Proof.eps
   have qq342 := @Cash.Proof.cLeaf ℝ qq7 qq341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq343 := Cash.Proof.pre (Cash.L.Lg qq268) 1 Cash.Proof.eps
   have qq344 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)
   have qq345 := @Cash.Proof.cLeaf ℝ qq7 qq341 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq346 := @Cash.Proof.cLeaf ℝ qq7 qq343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq347 := Cash.Proof.both _ _ _ _ _ _ _ qq345 qq346 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq348 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq341
   let qq349 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq343
   have qq350 := Cash.L.negD _ _ _ qq347 (@Cash.L.topD ℝ qq7 (Cash.Proof.node qq348 qq349))
   have qq357 := Cash.Proof.preR (Pile.e x) _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq18)
   have qq358 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) qq357 rfl
   have qq359 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq18) rfl
   have qq360 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 10) (@Cash.Proof.normAtom ℝ qq7 qq17) qq359
   have qq361 := Cash.Proof.normMul _ _ _ _ _ qq360 (@Cash.Proof.normAtom ℝ qq7 (Pile.e x)) qq358
   have qq362 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Pile.ramp x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq363 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Pile.ramp x)) qq362
   have qq364 := Cash.Proof.normSub _ _ _ _ _ qq361 qq363 (@Cash.Proof.ajs ℝ _ _ _)
   have qq365 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq364 (@Pile.ramp_le t r q.src x)
   have qq366 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Pile.ramp x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq367 := @Cash.Proof.cLeaf ℝ qq7 qq257 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have qq368 := Cash.Proof.both _ _ _ _ _ _ _ qq366 qq367 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq369 := @Cash.Proof.cLeaf ℝ qq7 qq257 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have qq370 := Cash.Proof.both _ _ _ _ _ _ _ qq362 qq369 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq371 := Cash.L.negD _ _ 6 qq370 (Cash.L.negD _ _ 5 qq368 (Cash.L.packD _ _ qq365))
   have qq372 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10, 0, 0⟩ qq257)
   have qq373 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨10, 0, 0⟩ qq257)
   let qq374 := Cash.Proof.pre (Cash.L.Lg qq258) 1 Cash.Proof.eps
   have qq375 := @Cash.Proof.cLeaf ℝ qq7 qq374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq376 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ qq257)) 1 Cash.Proof.eps
   have qq377 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376)
   have qq378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq257) rfl
   let qq380 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374)
   have qq385 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Pile.e x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq386 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Pile.e x)) qq385
   have qq387 := @Cash.Proof.aj ℝ qq7 qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pile.e x) 1 Cash.Proof.eps))
   have qq388 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Shape.vol q.src)) qq386 qq387
   have qq389 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq388 (@Theater.Rolling.cap _ C r q.src x)
   have qq390 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Shape.vol q.src) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq391 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Pile.e x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq392 := Cash.Proof.both _ _ _ _ _ _ _ qq390 qq391 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq393 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Shape.vol q.src) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq394 := Cash.Proof.left0 _ _ _ _ _ qq393 (@Cash.Proof.azl ℝ qq7 qq14)
   have qq395 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq396 := Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps
   let qq397 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq396
   have qq398 := Cash.Proof.left1 _ _ _ _ _ qq395 (@Cash.Proof.azr ℝ qq7 qq397)
   let qq399 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
   have qq402 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq11)
   have qq403 := Cash.Proof.preB qq11 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq403 rfl
   have qq405 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Shape.vol q.src)) qq390
   have qq406 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Shape.vol q.src) 1 Cash.Proof.eps))
   have qq407 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq402 qq404) qq405 qq406
   have qq408 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq407 small
   have qq409 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps))
   have qq410 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps))
   have qq411 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
   have qq412 := @Cash.L.topD ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq11 2 Cash.Proof.eps))
   have qq413 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq414 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq415 := Cash.Proof.both _ _ _ _ _ _ _ qq413 qq414 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq420 := @Cash.Proof.hpos ℝ qq7 (⟨100000000, 0, 69314718⟩) rfl
   have qq421 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq422 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have qq423 := Cash.L.log2Upper _ _ qq68 (Cash.Proof.left1 _ _ _ _ _ qq421 qq422)
   have qq424 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq425 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq426 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq425 rfl
   have qq427 := Cash.Proof.mulL _ _ _ _ _ _ qq424 qq426 (@Cash.Proof.aj ℝ _ _ _)
   have qq428 := Cash.L.posScaleD _ _ _ 1 qq420 qq427 (Cash.L.packD _ _ qq423)
   have qq429 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq428
   have qq430 := @Cash.Proof.hpos ℝ qq7 (⟨6383452201878962945452057521027, 0, 2083324999999⟩) rfl
   have qq431 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq432 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (⟨0, 368374988399157353314932, 83332⟩) qq425 rfl
   have qq433 := Cash.Proof.mulL _ _ _ _ _ _ qq431 qq432 (@Cash.Proof.aj ℝ _ _ _)
   let qq434 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 9 Cash.Proof.eps)
   have qq435 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq434
   let qq436 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 18 Cash.Proof.eps)
   have qq437 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq436
   have qq438 := Cash.Proof.preB qq17 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq439 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq438 rfl
   have qq440 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq441 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq442 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps))
   have qq443 := Cash.L.sqLinked _ _ _ _ _ _ qq435 qq437 qq439 qq440 (Cash.Proof.left1 _ _ _ _ _ qq441 qq442)
   have qq444 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)
   have qq445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) qq444 (@Eq.refl Bool true)
   have qq446 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)
   have qq447 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) qq446 (@Eq.refl Bool true)
   have qq448 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
   have qq449 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq443)) (Cash.Proof.mulL _ _ _ _ _ _ qq445 qq447 qq448)
   have qq450 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))
   let qq451 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 5000 Cash.Proof.eps)
   have qq452 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq451
   have qq453 := Cash.Proof.preB qq17 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq453 rfl
   have qq455 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq456 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq457 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps))
   have qq458 := Cash.L.sqLinked _ _ _ _ _ _ qq450 qq452 qq454 qq455 (Cash.Proof.left1 _ _ _ _ _ qq456 qq457)
   have qq459 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)
   have qq460 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq459 (@Eq.refl Bool true)
   have qq461 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq462 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) qq461 (@Eq.refl Bool true)
   have qq463 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq464 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq458)) (Cash.Proof.mulL _ _ _ _ _ _ qq460 qq462 qq463)
   have qq465 := Cash.Proof.hadd _ _ _ _ _ qq449 qq464 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq466 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq429 qq430 qq433) qq465 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq467 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq468 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq469 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))
   have qq470 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq37) qq213 qq467 (Cash.Proof.left1 _ _ _ _ _ qq468 qq469)
   have qq471 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)
   have qq472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1279872, 0, 0⟩) (⟨1279872, 0, 0⟩) qq471 (@Eq.refl Bool true)
   have qq473 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)
   have qq474 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1279872, 0, 0⟩) (⟨0, 2559744, 0⟩) qq473 (@Eq.refl Bool true)
   have qq475 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1279872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
   have qq476 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq470)) (Cash.Proof.mulL _ _ _ _ _ _ qq472 qq474 qq475)
   have qq477 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq466 qq476 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq478 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 10000 Cash.Proof.eps)
   have qq479 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq478
   have qq480 := Cash.Proof.preB qq17 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq480 rfl
   have qq482 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq483 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq484 := Cash.Proof.pre (Cash.L.Lg qq478) 1 Cash.Proof.eps
   have qq485 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484)
   have qq486 := Cash.L.sqLinked _ _ _ _ _ _ qq452 qq479 qq481 qq482 (Cash.Proof.left0 _ _ _ _ _ qq483 qq485)
   have qq487 := @Cash.Proof.cLeaf ℝ qq7 qq484 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq488 := Cash.Proof.both _ _ _ _ _ _ _ qq483 qq487 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq489 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq484) rfl
   have qq490 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq459 rfl
   have qq491 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq484)
   have qq492 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq490 qq489 qq491) (Cash.L.negD _ _ 4 qq488 (Cash.L.packD _ _ qq486))
   have qq493 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq484)) Cash.Proof.Kind.eq qq492
   have qq494 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq484) rfl
   have qq495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq459 rfl
   have qq496 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484)
   have qq497 := Cash.Proof.heqMul _ _ _ qq493 (Cash.Proof.mulL _ _ _ _ _ _ qq495 qq494 qq496)
   have qq498 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))
   have qq499 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq500 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq501 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))
   have qq502 := Cash.L.sqLinked _ _ _ _ _ _ qq498 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq60) qq134 qq499 (Cash.Proof.left1 _ _ _ _ _ qq500 qq501)
   have qq503 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)
   have qq504 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199980000, 0, 0⟩) (⟨199980000, 0, 0⟩) qq503 (@Eq.refl Bool true)
   have qq505 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq506 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨199980000, 0, 0⟩) (⟨0, 399960000, 0⟩) qq505 (@Eq.refl Bool true)
   have qq507 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq508 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq502)) (Cash.Proof.mulL _ _ _ _ _ _ qq504 qq506 qq507)
   have qq509 := Cash.Proof.hadd _ _ _ _ _ qq497 qq508 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq511 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq151)
   have qq512 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)) qq152
   have qq513 := @Cash.Proof.cLeaf ℝ qq7 qq151 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq514 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq515 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
   have qq516 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq514 qq515) qq513 qq515
   have qq517 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq41) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) qq210 qq512 qq516
   have qq518 := @Cash.L.weaken ℝ _ qq39 1 3 rfl (Cash.L.refute _ _ qq172)
   have qq519 := fun (qq510 : Cash.L.D qq511 3) => Cash.L.orClash _ _ _ _ qq517 qq518 qq510
   have qq520 := @Cash.L.unpackD ℝ qq7 qq511 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq519)
   have qq521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2559744, 0, 0⟩) (⟨0, 2559744, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq522 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2559744, 0, 0⟩) (⟨2559744, 0, 0⟩) qq473 rfl
   have qq523 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)
   have qq524 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2559744, 0, 0⟩) (⟨0, 2559744, 0⟩) qq523 (@Eq.refl Bool true)
   have qq525 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))
   have qq526 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)
   have qq527 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq522 qq524 qq525) qq521 qq526
   have qq528 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))
   have qq529 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq530 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq531 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))
   have qq532 := Cash.L.sqLinked _ _ _ _ _ _ qq528 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq32) qq220 qq529 (Cash.Proof.left1 _ _ _ _ _ qq530 qq531)
   have qq533 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)
   have qq534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨159984, 0, 0⟩) (⟨159984, 0, 0⟩) qq533 (@Eq.refl Bool true)
   have qq535 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq536 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨159984, 0, 0⟩) (⟨0, 319968, 0⟩) qq535 (@Eq.refl Bool true)
   have qq537 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq538 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq532)) (Cash.Proof.mulL _ _ _ _ _ _ qq534 qq536 qq537)
   have qq539 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))
   have qq540 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))
   have qq541 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq542 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq539 qq540) qq541
   have qq543 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)
   have qq544 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq520 qq527) qq538 (Cash.Proof.left0 _ _ _ _ _ qq542 qq543)
   let qq546 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 39 Cash.Proof.eps)
   let qq547 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)
   let qq548 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 38 Cash.Proof.eps)
   let qq549 := Cash.Proof.node qq547 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)))
   have qq550 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq548
   have qq551 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq546
   have qq552 := Cash.Proof.preB qq17 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq553 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq552 rfl
   have qq554 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)) qq251
   have qq555 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq556 := Cash.Proof.both _ _ _ _ _ _ _ qq245 qq555 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq557 := Cash.Proof.left1 _ _ _ _ _ qq556 (@Cash.Proof.azr ℝ qq7 qq547)
   have qq558 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq550 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq551 qq553 qq554 qq557
   let qq562 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 19 Cash.Proof.eps)
   let qq566 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 8 Cash.Proof.eps)
   let qq568 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 4 Cash.Proof.eps)
   let qq570 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2 Cash.Proof.eps)
   have qq571 := Cash.Proof.preB qq17 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq572 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq571 rfl
   have qq574 := fun (qq569 : Cash.L.D qq570 6) => Cash.L.Product.conflict _ _ _ qq572 _ _ _ (Cash.L.refute _ _ qq255) (Cash.L.refute _ _ qq255) qq569 (@Eq.refl Bool true)
   have qq575 := Cash.Proof.preB qq17 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq575 rfl
   have qq578 := fun (qq567 : Cash.L.D qq568 6) => Cash.L.Product.conflict _ _ _ qq576 _ _ _ (Cash.L.refute _ _ qq574) (Cash.L.refute _ _ qq574) qq567 (@Eq.refl Bool true)
   have qq579 := Cash.Proof.preB qq17 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq579 rfl
   have qq582 := fun (qq565 : Cash.L.D qq566 6) => Cash.L.Product.conflict _ _ _ qq580 _ _ _ (Cash.L.refute _ _ qq578) (Cash.L.refute _ _ qq578) qq565 (@Eq.refl Bool true)
   have qq583 := Cash.Proof.preB qq17 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq583 rfl
   have qq586 := fun (qq564 : Cash.L.D qq434 6) => Cash.L.Product.conflict _ _ _ qq584 _ _ _ (Cash.L.refute _ _ qq582) (Cash.L.refute _ _ qq255) qq564 (@Eq.refl Bool true)
   have qq588 := fun (qq563 : Cash.L.D qq436 6) => Cash.L.Product.conflict _ _ _ qq439 _ _ _ (Cash.L.refute _ _ qq586) (Cash.L.refute _ _ qq586) qq563 rfl
   have qq589 := Cash.Proof.preB qq17 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq590 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq589 rfl
   have qq592 := fun (qq561 : Cash.L.D qq562 6) => Cash.L.Product.conflict _ _ _ qq590 _ _ _ (Cash.L.refute _ _ qq588) (Cash.L.refute _ _ qq255) qq561 (@Eq.refl Bool true)
   have qq593 := Cash.Proof.preB qq17 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq594 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq593 rfl
   have qq596 := fun (qq560 : Cash.L.D qq548 6) => Cash.L.Product.conflict _ _ _ qq594 _ _ _ (Cash.L.refute _ _ qq592) (Cash.L.refute _ _ qq592) qq560 (@Eq.refl Bool true)
   have qq598 := fun (qq559 : Cash.L.D qq546 6) => Cash.L.Product.conflict _ _ _ qq553 _ _ _ (Cash.L.refute _ _ qq596) (Cash.L.refute _ _ qq255) qq559 rfl
   have qq599 := @Cash.L.weaken ℝ _ qq546 1 3 rfl (Cash.L.refute _ _ qq598)
   have qq600 := fun (qq545 : Cash.L.D qq549 3) => Cash.L.orClash _ _ _ _ qq558 qq599 qq545
   have qq601 := @Cash.L.unpackD ℝ qq7 qq549 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq600)
   have qq602 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)
   have qq603 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) qq602 (@Eq.refl Bool true)
   have qq604 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq605 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)
   have qq606 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) qq605 (@Eq.refl Bool true)
   have qq607 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq608 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq548) 1 Cash.Proof.eps)))
   have qq609 := Cash.Proof.mulL _ _ _ _ _ _ qq603 (Cash.Proof.mulL _ _ _ _ _ _ qq604 qq606 qq607) qq608
   have qq610 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))
   have qq611 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))
   have qq612 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq613 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq610 qq611) qq612
   have qq614 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq548) 1 Cash.Proof.eps)))
   have qq615 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 256, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)
   have qq616 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq613 qq614) qq615
   have qq617 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq544 (Cash.Proof.heqMul _ _ _ qq601 qq609) qq616
   let qq619 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨10, 0, 0⟩ qq18)) 1 Cash.Proof.eps
   let qq620 := Cash.Proof.node (Cash.Proof.node qq397 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619)
   have qq621 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨10, 0, 0⟩ qq18)
   have qq622 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) qq397
   have qq623 := @Cash.Proof.cLeaf ℝ qq7 qq619 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq624 := @Cash.Proof.cLeaf ℝ qq7 qq396 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq625 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376)
   have qq626 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq624 qq625) qq623 qq377
   have qq627 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq621 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq14) qq372 qq358 qq622 qq626
   have qq628 := @Cash.Proof.cLeaf ℝ qq7 qq619 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq629 := @Cash.Proof.cLeaf ℝ qq7 qq396 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq630 := @Cash.Proof.cLeaf ℝ qq7 qq376 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq631 := Cash.Proof.both _ _ _ _ _ _ _ qq629 qq630 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq632 := Cash.Proof.both _ _ _ _ _ _ _ qq631 qq628 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq636 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397
   have qq637 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))
   have qq638 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq639 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq636 qq637) qq638
   have qq640 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)
   have qq641 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq642 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376) (Cash.Proof.leaf
     ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)))
   have qq643 := Cash.Proof.both _ _ _ _ _ _ _ qq639 (Cash.Proof.left0 _ _ _ _ _ qq640 qq641) qq642
   have qq644 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619)
   have qq645 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq41) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq619))
   have qq647 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq648 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq649 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps))
   have qq650 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq43) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq41) qq208 qq647 (Cash.Proof.left1 _ _ _ _ _ qq648 qq649)
   have qq651 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2559744, 0, 0⟩) (⟨2559744, 0, 0⟩) qq523 rfl
   have qq652 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)
   have qq653 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2559744, 0, 0⟩) (⟨0, 5119488, 0⟩) qq652 (@Eq.refl Bool true)
   have qq654 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))
   have qq655 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq650)) (Cash.Proof.mulL _ _ _ _ _ _ qq651 qq653 qq654)
   have qq656 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))
   let qq657 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 312 Cash.Proof.eps)
   have qq658 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq657
   have qq659 := Cash.Proof.preB qq17 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq660 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq659 rfl
   have qq661 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq662 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq663 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq664 := Cash.L.sqLinked _ _ _ _ _ _ qq656 qq658 qq660 qq661 (Cash.Proof.left1 _ _ _ _ _ qq662 qq663)
   have qq665 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)
   have qq666 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) qq665 (@Eq.refl Bool true)
   have qq667 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq668 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) qq667 (@Eq.refl Bool true)
   have qq669 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq670 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq664)) (Cash.Proof.mulL _ _ _ _ _ _ qq666 qq668 qq669)
   have qq671 := Cash.Proof.hadd _ _ _ _ _ qq655 qq670 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq672 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps) (⟨0, 2559744, 0⟩) (⟨2559744, 0, 0⟩) rfl
   have qq673 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq674 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq675 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq672 qq673) qq674
   have qq676 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq677 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq678 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)
   have qq679 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq680 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq677 qq678) qq679
   have qq681 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq43) 1 Cash.Proof.eps))
   have qq682 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq675 qq676) (Cash.Proof.right0 _ _ _ _ _ qq680 qq681) (@Cash.Proof.aj ℝ _ _ _)
   have qq683 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf
     ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619))
   have qq685 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))
   have qq686 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq687 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq688 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq685 qq686) qq687
   have qq689 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf
     ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf
     ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))
   have qq690 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)
   have qq691 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619)
   have qq692 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484)
     (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf
     ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 319968, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq619))
   have qq693 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq688 qq689) (Cash.Proof.right0 _ _ _ _ _ qq690 qq691) qq692
   have qq695 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq696 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq697 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps))
   have qq698 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq53) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq51) qq195 qq695 (Cash.Proof.left1 _ _ _ _ _ qq696 qq697)
   have qq699 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)
   have qq700 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20477952, 0, 0⟩) (⟨20477952, 0, 0⟩) qq699 (@Eq.refl Bool true)
   have qq701 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)
   have qq702 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20477952, 0, 0⟩) (⟨0, 40955904, 0⟩) qq701 (@Eq.refl Bool true)
   have qq703 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
   have qq704 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq698)) (Cash.Proof.mulL _ _ _ _ _ _ qq700 qq702 qq703)
   have qq705 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq706 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq707 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq708 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq35) qq528 qq218 qq705 (Cash.Proof.left1 _ _ _ _ _ qq706 qq707)
   have qq709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨319968, 0, 0⟩) (⟨319968, 0, 0⟩) qq535 rfl
   have qq710 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps)
   have qq711 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨319968, 0, 0⟩) (⟨0, 639936, 0⟩) qq710 (@Eq.refl Bool true)
   have qq712 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨319968, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq713 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq708)) (Cash.Proof.mulL _ _ _ _ _ _ qq709 qq711 qq712)
   let qq717 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 4 Cash.Proof.eps)
   let qq734 := Cash.Proof.pre (Cash.L.Lg qq717) 1 Cash.Proof.eps
   let qq735 := Cash.Proof.pre (Real.log qq262) 1 Cash.Proof.eps
   let qq736 := Cash.Proof.node (Cash.Proof.node qq348 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)
   have qq737 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq717
   have qq738 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq262) (@Cash.Proof.normAtom ℝ _ _)
   have qq739 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq735)
   have qq740 := @Cash.Proof.cLeaf ℝ qq7 qq735 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq741 := @Cash.Proof.cLeaf ℝ qq7 qq734 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq742 := Cash.Proof.left1 _ _ _ _ _ qq741 (@Cash.Proof.azr ℝ qq7 qq348)
   have qq743 := Cash.Proof.both _ _ _ _ _ _ _ qq742 qq740 (@Cash.Proof.azr ℝ qq7 qq348)
   have qq744 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq737 qq738 qq338 qq321 qq739 qq743
   have qq748 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨319968, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq749 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨319968, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)
   have qq750 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq342 qq748) qq749
   have qq751 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)
   have qq752 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨319968, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735))
   have qq755 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq21 312 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 319968, 0⟩) (⟨319968, 0, 0⟩) rfl
   have qq756 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)
   have qq757 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)
   have qq758 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq755 qq756) qq757
   have qq759 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734))
   have qq760 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)))
   have qq761 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq758 qq759) qq760
   have qq762 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf
     ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))
   have qq763 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)
   have qq764 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq765 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq766 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)
   have qq767 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
   have qq768 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))
   have qq769 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq763 qq764 qq765) (Cash.Proof.right0 _ _ _ _ _ qq766 qq767) qq768
   have qq770 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484)
     (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2559744, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq39) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf
     ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq735)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
   have qq771 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq761 qq762) qq769 qq770
   have qq773 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq451) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq774 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps))
   have qq775 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨6383452201878962945452057521027, 0, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps))
   have qq776 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq773 qq774) qq775
   have qq777 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨6383452201878962945452057521027, 0, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨1279872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))
   have qq778 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps) (⟨0, 2559744, 0⟩) (⟨2559744, 0, 0⟩) rfl
   have qq779 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))
   have qq780 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))
   have qq781 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq778 qq779) qq780
   have qq782 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397
   have qq783 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq784 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq781 qq782) qq783
   have qq785 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))
   have qq786 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734))
   have qq787 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq784 qq785) qq786
   have qq788 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq776 qq777) qq787 (@Cash.Proof.aj ℝ _ _ _)
   have qq789 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6383452201878962945452057521027, 0, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq436) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1279872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf
     ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) qq397) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨20477952, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq376)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq244)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))
   have qq790 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)
   have qq791 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151)
   have qq792 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq793 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq794 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) (Cash.Proof.leaf ⟨0, 2559744, 0⟩ qq151))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq795 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq790 qq791) (Cash.Proof.right0 _ _ _ _ _ qq792 qq793) qq794
   have qq796 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 368374988399157353314932, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))
   have qq797 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) (Cash.Proof.leaf
     ⟨0, 2559744, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 639936, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 368374988399157353314932, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq735)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
   have qq798 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq788 qq789) (Cash.Proof.both _ _ _ _ _ _ _ qq795 qq796 qq797) (@Cash.Proof.aj ℝ _ _ _)
   let qq800 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 78 Cash.Proof.eps)
   have qq801 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq800
   have qq802 := Cash.Proof.preB qq17 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq803 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq802 rfl
   have qq804 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq805 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq806 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq807 := Cash.L.sqLinked _ _ _ _ _ _ qq801 qq656 qq803 qq804 (Cash.Proof.left1 _ _ _ _ _ qq805 qq806)
   have qq808 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) qq667 rfl
   have qq809 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)
   have qq810 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) qq809 (@Eq.refl Bool true)
   have qq811 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq800) 1 Cash.Proof.eps))
   have qq812 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq807)) (Cash.Proof.mulL _ _ _ _ _ _ qq808 qq810 qq811)
   have qq820 := fun (qq818 : Cash.L.D qq252 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq243
     (Cash.Proof.left0 _ _ _ _ _ qq245 qq247) _ _ 6 1 (Cash.L.refute _ _ qq190) (@Cash.L.topD ℝ qq7 qq19) (Cash.L.negD _ _ 5 qq241 (Cash.L.packD _ _ qq238)) (@Cash.L.negD ℝ _ qq252 _ 2 qq250 qq818) rfl
   have qq821 := @Cash.L.unpackD ℝ qq7 qq252 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq820)
   have qq822 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq823 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999, 0, 0⟩) (⟨0, 9999, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq246) rfl
   have qq824 := Cash.Proof.mulL _ _ _ _ _ _ qq822 qq823 (@Cash.Proof.aj ℝ _ _ _)
   have qq825 := Cash.Proof.hmul _ _ _ _ _ qq821 (@Cash.Proof.hpos ℝ qq7 (⟨9999, 0, 0⟩) rfl) qq824
   have qq826 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq827 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq828 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps))
   have qq829 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq47) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq45) qq203 qq826 (Cash.Proof.left1 _ _ _ _ _ qq827 qq828)
   have qq830 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)
   have qq831 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5119488, 0, 0⟩) (⟨5119488, 0, 0⟩) qq830 (@Eq.refl Bool true)
   have qq832 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)
   have qq833 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5119488, 0, 0⟩) (⟨0, 10238976, 0⟩) qq832 (@Eq.refl Bool true)
   have qq834 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq835 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq829)) (Cash.Proof.mulL _ _ _ _ _ _ qq831 qq833 qq834)
   have qq842 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)
   have qq843 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq844 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
   have qq845 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq842 qq843) qq844
   have qq846 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246)
   have qq848 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq263
   have qq849 := @Cash.Proof.aLeaf ℝ qq7 qq734 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq850 := @Cash.Proof.cLeaf ℝ qq7 qq734 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq851 := Cash.Proof.pre (Cash.L.Lg qq263) 1 Cash.Proof.eps
   have qq852 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
   have qq853 := Cash.L.sqLinked _ _ _ _ _ _ qq737 qq848 qq329 qq849 (Cash.Proof.left0 _ _ _ _ _ qq850 qq852)
   have qq854 := @Cash.Proof.cLeaf ℝ qq7 qq851 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq855 := Cash.Proof.both _ _ _ _ _ _ _ qq850 qq854 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq856 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq734) rfl
   have qq857 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq851) rfl
   have qq858 := Cash.Proof.mulL _ _ _ _ _ _ qq856 qq857 (@Cash.Proof.aj ℝ _ _ _)
   have qq859 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq858 (Cash.L.negD _ _ 4 qq855 (Cash.L.packD _ _ qq853))
   have qq860 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq851)) Cash.Proof.Kind.eq qq859
   have qq861 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq734) rfl
   have qq862 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq851) rfl
   have qq863 := Cash.Proof.mulL _ _ _ _ _ _ qq861 qq862 (@Cash.Proof.aj ℝ _ _ _)
   have qq864 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq865 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq866 := Cash.Proof.pre (Cash.L.Lg qq49) 1 Cash.Proof.eps
   have qq867 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq866)
   have qq868 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq51) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq49) qq198 qq864 (Cash.Proof.left0 _ _ _ _ _ qq865 qq867)
   have qq869 := @Cash.Proof.cLeaf ℝ qq7 qq866 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq870 := Cash.Proof.both _ _ _ _ _ _ _ qq865 qq869 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq866) rfl
   have qq872 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq699 rfl
   have qq873 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq866)
   have qq874 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq872 qq871 qq873) (Cash.L.negD _ _ 4 qq870 (Cash.L.packD _ _ qq868))
   have qq875 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq866)) Cash.Proof.Kind.eq qq874
   have qq876 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20477952, 0⟩) (⟨10238976, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq866) rfl
   have qq877 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20477952, 0⟩) (⟨0, 20477952, 0⟩) qq699 rfl
   have qq878 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)
   have qq879 := Cash.Proof.heqMul _ _ _ qq875 (Cash.Proof.mulL _ _ _ _ _ _ qq877 qq876 qq878)
   have qq880 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq860 qq863) qq879 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq881 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq734))
   have qq882 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866))
   have qq883 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq884 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq734)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
   have qq885 := Cash.Proof.both _ _ _ _ _ _ _ qq881 (Cash.Proof.left0 _ _ _ _ _ qq882 qq883) qq884
   have qq886 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ qq734))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246)
   have qq888 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)
     (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))
   have qq889 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq890 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq734)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)
     (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
   have qq891 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq888 qq889) qq890
   have qq892 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246)
   have qq893 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)))
   have qq894 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ qq734))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))))
   have qq895 := Cash.Proof.both _ _ _ _ _ _ _ qq891 (Cash.Proof.left1 _ _ _ _ _ qq892 qq893) qq894
   have qq897 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq562
   have qq898 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq899 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq900 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq901 := Cash.L.sqLinked _ _ _ _ _ _ qq897 qq550 qq594 qq898 (Cash.Proof.left1 _ _ _ _ _ qq899 qq900)
   have qq902 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) qq605 rfl
   have qq903 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)
   have qq904 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) qq903 (@Eq.refl Bool true)
   have qq905 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq906 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq901)) (Cash.Proof.mulL _ _ _ _ _ _ qq902 qq904 qq905)
   have qq907 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq908 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq909 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq734)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
   have qq910 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq907 qq908) qq909
   have qq911 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq912 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246)
     (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)))
   have qq913 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨2, 0, 0⟩ qq734))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq10)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ qq866)))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))))
   have qq914 := Cash.Proof.both _ _ _ _ _ _ _ qq910 (Cash.Proof.left0 _ _ _ _ _ qq911 qq912) qq913
   have qq916 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq917 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq918 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps))
   have qq919 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq65) qq127 qq916 (Cash.Proof.left1 _ _ _ _ _ qq917 qq918)
   have qq920 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)
   have qq921 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599840000, 0, 0⟩) (⟨1599840000, 0, 0⟩) qq920 (@Eq.refl Bool true)
   have qq922 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)
   have qq923 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1599840000, 0, 0⟩) (⟨0, 3199680000, 0⟩) qq922 (@Eq.refl Bool true)
   have qq924 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps))
   have qq925 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq919)) (Cash.Proof.mulL _ _ _ _ _ _ qq921 qq923 qq924)
   have qq926 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq927 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq928 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
   have qq929 := Cash.L.sqLinked _ _ _ _ _ _ qq300 qq409 qq404 qq926 (Cash.Proof.left1 _ _ _ _ _ qq927 qq928)
   have qq930 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq12) rfl
   have qq931 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)
   have qq932 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq931 (@Eq.refl Bool true)
   have qq933 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))
   have qq934 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq929)) (Cash.Proof.mulL _ _ _ _ _ _ qq930 qq932 qq933)
   let qq936 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq866) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))) qq152
   have qq937 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq866) qq152
   have qq938 := @Cash.Proof.cLeaf ℝ qq7 qq866 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq939 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq940 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq941 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq938 qq939) qq513 qq940
   have qq942 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq49) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq47) qq200 qq937 qq941
   have qq943 := @Cash.L.weaken ℝ _ qq47 1 3 rfl (Cash.L.refute _ _ qq164)
   have qq944 := @Cash.Proof.cLeaf ℝ qq7 qq151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq945 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq946 := Cash.Proof.both _ _ _ _ _ _ _ qq869 qq945 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq947 := Cash.Proof.both _ _ _ _ _ _ _ qq946 qq944 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq949 := fun (qq935 : Cash.L.D qq936 3) => Cash.L.orClash _ _ _ _ qq942 qq943 (Cash.L.negD _ _ _ qq947 qq935)
   have qq950 := @Cash.L.unpackD ℝ qq7 qq936 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq949)
   have qq951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10238976, 0⟩) (⟨0, 10238976, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq952 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10238976, 0⟩) (⟨0, 10238976, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq866) rfl
   have qq953 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10238976, 0⟩) (⟨10238976, 0, 0⟩) qq832 rfl
   have qq954 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq955 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq151)
   have qq956 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq952 qq953 qq954) qq951 qq955
   have qq957 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))
   have qq958 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Real.log qq11) 1 Cash.Proof.eps))
   have qq959 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)))
   have qq960 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq957 qq958) qq959
   have qq961 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq47) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq151)
   have qq962 := Cash.Proof.hadd _ _ _ _ _ qq934 (Cash.Proof.heqMul _ _ _ qq950 qq956) (Cash.Proof.right0 _ _ _ _ _ qq960 qq961)
   have qq963 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq47) 1 Cash.Proof.eps)))
   have qq964 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))
   have qq965 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)))
   have qq966 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq963 qq964) qq965
   have qq967 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq151)
   have qq968 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq151))
   have qq969 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq925 qq962 (Cash.Proof.both _ _ _ _ _ _ _ qq966 qq967 qq968)
   let qq971 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))) qq152
   have qq972 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) qq152
   have qq973 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq974 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))
   have qq975 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))
   have qq976 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq973 qq974) qq513 qq975
   have qq977 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq45) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq43) qq205 qq972 qq976
   have qq978 := @Cash.L.weaken ℝ _ qq43 1 3 rfl (Cash.L.refute _ _ qq168)
   have qq979 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq980 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq981 := Cash.Proof.both _ _ _ _ _ _ _ qq979 qq980 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq982 := Cash.Proof.both _ _ _ _ _ _ _ qq981 qq944 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq984 := fun (qq970 : Cash.L.D qq971 3) => Cash.L.orClash _ _ _ _ qq977 qq978 (Cash.L.negD _ _ _ qq982 qq970)
   have qq985 := @Cash.L.unpackD ℝ qq7 qq971 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq984)
   have qq986 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5119488, 0⟩) (⟨0, 5119488, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq987 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5119488, 0⟩) (⟨0, 5119488, 0⟩) qq830 rfl
   have qq988 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5119488, 0⟩) (⟨5119488, 0, 0⟩) qq652 rfl
   have qq989 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))
   have qq990 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151)
   have qq991 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq987 qq988 qq989) qq986 qq990
   have qq992 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))
   have qq993 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq994 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq995 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734)
   have qq996 := Cash.L.sqLinked _ _ _ _ _ _ qq992 qq737 qq273 qq993 (Cash.Proof.left1 _ _ _ _ _ qq994 qq995)
   have qq997 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq734) rfl
   have qq998 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)
   have qq999 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) qq998 (@Eq.refl Bool true)
   have qq1000 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1001 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq996)) (Cash.Proof.mulL _ _ _ _ _ _ qq997 qq999 qq1000)
   have qq1002 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1003 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq1004 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))
   have qq1005 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1002 qq1003) qq1004
   have qq1006 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))) (Cash.Proof.leaf
     ⟨0, 5119488, 0⟩ qq151)
   have qq1007 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq985 qq991) qq1001 (Cash.Proof.left0 _ _ _ _ _ qq1005 qq1006)
   have qq1008 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Real.log qq11)) qq307
   have qq1009 := @Cash.Proof.cLeaf ℝ qq7 qq735 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1010 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq1009
   have qq1011 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq735)
   have qq1012 := Cash.Proof.normSub _ _ _ _ _ qq1008 qq1010 qq1011
   have qq1013 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq1012 (And.right (And.right (Cash.L.Rules.inv qq11)))
   have qq1014 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq309 _ _ _ _ qq303 qq740 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (Cash.L.packD _ _ qq1013)
   have qq1015 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq309 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq735)) Cash.Proof.Kind.eq qq1014
   have qq1016 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq735) rfl
   have qq1017 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) qq931 rfl
   have qq1018 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735)
   have qq1019 := Cash.Proof.heqMul _ _ _ qq1015 (Cash.Proof.mulL _ _ _ _ _ _ qq1017 qq1016 qq1018)
   have qq1020 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))
   have qq1021 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre
     (Real.log qq11) 1 Cash.Proof.eps)))
   have qq1022 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))))
   have qq1023 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1020 qq1021) qq1022
   have qq1024 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735)
   have qq1025 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735))
   have qq1026 := Cash.Proof.both _ _ _ _ _ _ _ qq1023 qq1024 qq1025
   have qq1027 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1007 qq1019 qq1026
   have qq1028 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1029 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1030 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1031 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq30) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) qq226 qq1028 (Cash.Proof.left1 _ _ _ _ _ qq1029 qq1030)
   have qq1032 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)
   have qq1033 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79992, 0, 0⟩) (⟨79992, 0, 0⟩) qq1032 (@Eq.refl Bool true)
   have qq1034 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)
   have qq1035 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79992, 0, 0⟩) (⟨0, 159984, 0⟩) qq1034 (@Eq.refl Bool true)
   have qq1036 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
   have qq1037 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1031)) (Cash.Proof.mulL _ _ _ _ _ _ qq1033 qq1035 qq1036)
   have qq1038 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1039 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre
     (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1040 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))))
   have qq1041 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1038 qq1039) qq1040
   have qq1042 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
   have qq1043 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735)
   have qq1044 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ qq151)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735))
   have qq1045 := Cash.Proof.both _ _ _ _ _ _ _ qq1041 (Cash.Proof.left0 _ _ _ _ _ qq1042 qq1043) qq1044
   have qq1046 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1027 qq1037 qq1045
   have qq1047 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1048 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))
   have qq1049 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1050 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1047 qq1048) qq1049
   have qq1051 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1052 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866) (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps))
   have qq1053 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))))
   have qq1054 := Cash.Proof.both _ _ _ _ _ _ _ qq1052 (Cash.Proof.left1 _ _ _ _ _ qq1050 qq1051) qq1053
   have qq1055 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10238976, 0⟩ qq866))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))
   have qq1056 := @Cash.Proof.aLeaf ℝ qq7 qq151 (⟨0, 10238976, 0⟩) (⟨0, 5119488, 0⟩) (⟨0, 15358464, 0⟩) rfl
   have qq1057 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
   have qq1058 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151)
   have qq1059 := Cash.Proof.both _ _ _ _ _ _ _ qq1057 qq1056 qq1058
   have qq1060 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735)
   have qq1061 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq734) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5119488, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 10238976, 0⟩ qq866)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (Cash.Proof.leaf ⟨10238976, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735))
   have qq1062 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1054 qq1055) (Cash.Proof.right0 _ _ _ _ _ qq1059 qq1060) qq1061
   have qq1063 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq969 qq1046 qq1062
   have qq1064 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps) (⟨5119488, 0, 0⟩) (⟨0, 5119488, 0⟩) rfl
   have qq1065 := Cash.Proof.left0 _ _ _ _ _ qq1064 (@Cash.Proof.azl ℝ qq7 qq10)
   have qq1066 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10
   have qq1067 := @Cash.Proof.cLeaf ℝ qq7 qq866 (⟨10238976, 0, 0⟩) (⟨0, 10238976, 0⟩) rfl
   have qq1068 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)
   have qq1069 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)
   have qq1070 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1065 qq1066) (Cash.Proof.left1 _ _ _ _ _ qq1067 qq1068) qq1069
   have qq1071 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))
   have qq1072 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))
   have qq1073 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1070 qq1071) qq1072
   have qq1074 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps) (⟨0, 10238976, 0⟩) (⟨10238976, 0, 0⟩) rfl
   have qq1075 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
   have qq1076 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
   have qq1077 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1074 qq1075) qq1076
   have qq1078 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1079 := Cash.Proof.both _ _ _ _ _ _ _ qq1073 (Cash.Proof.right0 _ _ _ _ _ qq1077 qq1078) (@Cash.Proof.aj ℝ _ _ _)
   have qq1080 := @Cash.Proof.aLeaf ℝ qq7 qq734 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1081 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734)
   have qq1082 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734))
   have qq1083 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1080 qq1081) qq1082
   have qq1084 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq734)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨5119488, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))
   have qq1085 := Cash.Proof.both _ _ _ _ _ _ _ qq1083 qq1079 qq1084
   have qq1086 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
   have qq1087 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151)
   have qq1088 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)))
   have qq1089 := Cash.Proof.both _ _ _ _ _ _ _ qq1086 qq1087 qq1088
   have qq1090 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735)
   have qq1091 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 15358464, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))))
   have qq1092 := Cash.Proof.both _ _ _ _ _ _ _ qq1089 qq1090 qq1091
   have qq1093 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20477952, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq734))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq376)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨5119488, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374)
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 15358464, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ qq735) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.leaf
     ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)))))
   have qq1094 := Cash.Proof.both _ _ _ _ _ _ _ qq1085 qq1092 qq1093
   have qq1096 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)))
   have qq1097 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq1098 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq629 qq1096) qq1097
   have qq1099 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))
   have qq1100 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps) (⟨20477952, 0, 0⟩) (⟨0, 20477952, 0⟩) rfl
   have qq1101 := Cash.Proof.both _ _ _ _ _ _ _ qq1100 qq741 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1102 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps))))
   have qq1103 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1098 qq1099) qq1101 qq1102
   have qq1104 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨6383452201878962945452057521027, 0, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨1279872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) (Cash.Proof.leaf ⟨199980000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))))
   have qq1105 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have qq1106 := Cash.Proof.both _ _ _ _ _ _ _ qq1105 qq630 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1107 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨0, 256, 0⟩) (⟨9999, 0, 0⟩) (⟨9743, 0, 0⟩) rfl
   have qq1108 := Cash.Proof.right0 _ _ _ _ _ qq1107 (@Cash.Proof.aj ℝ _ _ qq10)
   have qq1109 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨9743, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)
   have qq1110 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9743, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))
   have qq1111 := Cash.Proof.both _ _ _ _ _ _ _ qq1106 (Cash.Proof.right0 _ _ _ _ _ qq1108 qq1109) qq1110
   have qq1112 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq548) 1 Cash.Proof.eps) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have qq1113 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨9743, 0, 0⟩ qq244) qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851))
   have qq1114 := Cash.Proof.both _ _ _ _ _ _ _ qq1111 qq1112 qq1113
   have qq1115 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps) (⟨0, 5119488, 0⟩) (⟨5119488, 0, 0⟩) rfl
   have qq1116 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1117 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Real.log qq11) 1 Cash.Proof.eps))
   have qq1118 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1115 qq1116) qq1117
   have qq1119 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1120 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1599840000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq11) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨79992, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1121 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1118 qq1119) qq1120
   have qq1122 := Cash.Proof.both _ _ _ _ _ _ _ qq1114 qq1121 (@Cash.Proof.aj ℝ _ _ _)
   have qq1123 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1103 qq1104) qq1122 (@Cash.Proof.aj ℝ _ _ _)
   have qq1124 := @Cash.Proof.aLeaf ℝ qq7 qq151 (⟨0, 2559744, 0⟩) (⟨0, 15358464, 0⟩) (⟨0, 17918208, 0⟩) rfl
   have qq1125 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) (Cash.Proof.leaf ⟨0, 17918208, 0⟩ qq151)
   have qq1126 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq1127 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq1128 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1129 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1126 qq1127) qq1128
   have qq1130 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) (Cash.Proof.leaf ⟨0, 17918208, 0⟩ qq151))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq1131 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1124 qq1125) qq1129 qq1130
   have qq1132 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3199680000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343))
     (Cash.Proof.leaf ⟨0, 17918208, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 639936, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 399960000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))))
   have qq1133 := @Cash.Proof.aLeaf ℝ qq7 qq735 (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq1134 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq735)
   have qq1135 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))
   have qq1136 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq53) 1 Cash.Proof.eps)))
   have qq1137 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq735)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
   have qq1138 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1133 qq1134) (Cash.Proof.right1 _ _ _ _ _ qq1135 qq1136) qq1137
   have qq1139 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 368374988399157353314932, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq619) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq735)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9999, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 40955904, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))))
   have qq1140 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1131 qq1132) (Cash.Proof.left1 _ _ _ _ _ qq1138 qq1139) (@Cash.Proof.aj ℝ _ _ _)
   have qq1141 := Cash.Proof.both _ _ _ _ _ _ _ qq1123 qq1140 (@Cash.Proof.aj ℝ _ _ _)
   let qq1148 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 1250 Cash.Proof.eps)
   let qq1150 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 625 Cash.Proof.eps)
   let qq1152 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 624 Cash.Proof.eps)
   have qq1156 := Cash.Proof.preB qq17 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq1157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1156 rfl
   have qq1159 := fun (qq1155 : Cash.L.D qq800 6) => Cash.L.Product.conflict _ _ _ qq1157 _ _ _ (Cash.L.refute _ _ qq598) (Cash.L.refute _ _ qq598) qq1155 (@Eq.refl Bool true)
   have qq1161 := fun (qq1154 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq803 _ _ _ (Cash.L.refute _ _ qq1159) (Cash.L.refute _ _ qq1159) qq1154 rfl
   have qq1163 := fun (qq1153 : Cash.L.D qq657 6) => Cash.L.Product.conflict _ _ _ qq660 _ _ _ (Cash.L.refute _ _ qq1161) (Cash.L.refute _ _ qq1161) qq1153 rfl
   have qq1164 := Cash.Proof.preB qq17 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq1165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1164 rfl
   have qq1167 := fun (qq1151 : Cash.L.D qq1152 6) => Cash.L.Product.conflict _ _ _ qq1165 _ _ _ (Cash.L.refute _ _ qq1163) (Cash.L.refute _ _ qq1163) qq1151 (@Eq.refl Bool true)
   have qq1168 := Cash.Proof.preB qq17 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq1169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1168 rfl
   have qq1171 := fun (qq1149 : Cash.L.D qq1150 6) => Cash.L.Product.conflict _ _ _ qq1169 _ _ _ (Cash.L.refute _ _ qq1167) (Cash.L.refute _ _ qq255) qq1149 (@Eq.refl Bool true)
   have qq1172 := Cash.Proof.preB qq17 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq1173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1172 rfl
   have qq1175 := fun (qq1147 : Cash.L.D qq1148 6) => Cash.L.Product.conflict _ _ _ qq1173 _ _ _ (Cash.L.refute _ _ qq1171) (Cash.L.refute _ _ qq1171) qq1147 (@Eq.refl Bool true)
   have qq1176 := Cash.Proof.preB qq17 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq1177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq1176 rfl
   have qq1179 := fun (qq1146 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq1177 _ _ _ (Cash.L.refute _ _ qq1175) (Cash.L.refute _ _ qq1175) qq1146
     (@Eq.refl Bool true)
   have qq1181 := fun (qq1145 : Cash.L.D qq451 6) => Cash.L.Product.conflict _ _ _ qq454 _ _ _ (Cash.L.refute _ _ qq1179) (Cash.L.refute _ _ qq1179) qq1145 rfl
   have qq1183 := fun (qq1144 : Cash.L.D qq478 6) => Cash.L.Product.conflict _ _ _ qq481 _ _ _ (Cash.L.refute _ _ qq1181) (Cash.L.refute _ _ qq1181) qq1144 rfl
   have qq1184 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq17)
   have qq1185 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1184 qq572) qq576
   have qq1186 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1185 qq580) (@Cash.Proof.normAtom ℝ qq7 qq17) qq584
   have qq1187 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1186 qq439) (@Cash.Proof.normAtom ℝ qq7 qq17) qq590
   have qq1188 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1187 qq594) (@Cash.Proof.normAtom ℝ qq7 qq17) qq553
   have qq1189 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1188 qq1157) qq803
   have qq1190 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1189 qq660) qq1165
   have qq1191 := Cash.Proof.powSucc _ _ _ _ _ qq1190 (@Cash.Proof.normAtom ℝ qq7 qq17) qq1169
   have qq1192 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1191 qq1173) qq1177
   have qq1193 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq1192 qq454) qq481
   have qq1194 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq17 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1195 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Nat.cast qq2.n)) (Cash.Proof.normNeg _ _ _ qq1193 qq1194) (@Cash.Proof.ajs ℝ _ qq298 _)
   have qq1196 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq1195 (And.left qq290)
   have qq1197 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq17 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1198 := Cash.Proof.both _ _ _ _ _ _ _ qq1197 qq291 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1199 := Cash.L.negD _ _ 5 qq1198 (Cash.L.packD _ _ qq1196)
   have qq1200 := Cash.Proof.both _ _ _ _ _ _ _ qq1194 qq296 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1201 := Cash.Proof.left0 _ _ _ _ _ qq1197 (@Cash.Proof.azl ℝ qq7 qq298)
   have qq1202 := @Cash.Proof.cLeaf ℝ qq7 qq484 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1205 := fun (qq1143 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq484) qq310) 1) => have qq1203 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ qq310 _ _ _ _ _ qq487 qq306 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq1143 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq299 qq479 qq1201 (Cash.Proof.left0 _ _ _ _ _ qq1202 qq305) _ _ 5 2 (@Cash.L.topD ℝ qq7 qq298) (Cash.L.refute _ _ qq1183) (Cash.L.negD _ _ 6 qq1200 qq1199) qq1203 (@Eq.refl Bool true) :)
   have qq1206 := Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ _ qq310 _ _ _ _ _ qq487 qq306 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (Cash.L.refute _ _ qq1205)
   have qq1207 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304)) Cash.Proof.Kind.ge qq1206
   have qq1208 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq570
   have qq1209 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq568
   have qq1210 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1211 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1212 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps))
   have qq1213 := Cash.L.sqLinked _ _ _ _ _ _ qq1208 qq1209 qq576 qq1210 (Cash.Proof.left1 _ _ _ _ _ qq1211 qq1212)
   have qq1214 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)
   have qq1215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) qq1214 (@Eq.refl Bool true)
   have qq1216 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)
   have qq1217 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) qq1216 (@Eq.refl Bool true)
   have qq1218 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1219 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1213)) (Cash.Proof.mulL _ _ _ _ _ _ qq1215 qq1217 qq1218)
   have qq1220 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq1152
   have qq1221 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1222 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq1223 := Cash.Proof.pre (Cash.L.Lg qq1152) 1 Cash.Proof.eps
   have qq1224 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1223)
   have qq1225 := Cash.L.sqLinked _ _ _ _ _ _ qq658 qq1220 qq1165 qq1221 (Cash.Proof.left0 _ _ _ _ _ qq1222 qq1224)
   have qq1226 := @Cash.Proof.cLeaf ℝ qq7 qq1223 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1227 := Cash.Proof.both _ _ _ _ _ _ _ qq1222 qq1226 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1228 := Cash.L.negD _ _ 4 qq1227 (Cash.L.packD _ _ qq1225)
   have qq1229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1223) rfl
   have qq1230 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq665 rfl
   have qq1231 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1223)
   have qq1232 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1230 qq1229 qq1231) qq1228
   have qq1233 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1223)) Cash.Proof.Kind.eq qq1232
   have qq1234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1223) rfl
   have qq1235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) qq665 rfl
   have qq1236 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)
   have qq1237 := Cash.Proof.heqMul _ _ _ qq1233 (Cash.Proof.mulL _ _ _ _ _ _ qq1235 qq1234 qq1236)
   have qq1238 := Cash.Proof.hadd _ _ _ _ _ qq1219 qq1237 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq1240 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374) qq349)
   have qq1242 := @Cash.Proof.cLeaf ℝ qq7 qq374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1243 := Cash.Proof.both _ _ _ _ _ _ _ qq1242 qq346 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1244 := Cash.Proof.both _ _ _ _ _ _ _ qq854 qq1243 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1245 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)
   have qq1246 := @Cash.Proof.cLeaf ℝ qq7 qq851 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1247 := Cash.Proof.both _ _ _ _ _ _ _ qq1246 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq375 qq344) qq344
   have qq1248 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq848 qq259 qq269 qq331 qq1245 qq1247
   have qq1252 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
   have qq1253 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)
   have qq1254 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)) qq349
   have qq1255 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq374)) qq349) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1256 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1253 qq1254) qq1255
   have qq1257 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)) qq349) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq570) 1 Cash.Proof.eps)))
   have qq1258 := Cash.Proof.both _ _ _ _ _ _ _ qq1252 qq1256 qq1257
   have qq1260 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq1261 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
   have qq1262 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))
   have qq1263 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) qq349
   have qq1264 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) qq349) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1265 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1262 qq1263) qq1264
   have qq1266 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) qq349) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)))
   have qq1267 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1260 qq1261) qq1265 qq1266
   let qq1270 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) qq152)
   have qq1271 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) qq152
   have qq1272 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1273 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
   have qq1274 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
   have qq1275 := Cash.Proof.both _ _ _ _ _ _ _ qq1272 (Cash.Proof.left1 _ _ _ _ _ qq513 qq1273) qq1274
   have qq1276 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq32) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq30) qq223 qq1271 qq1275
   have qq1277 := @Cash.L.weaken ℝ _ qq30 1 3 rfl (Cash.L.refute _ _ qq182)
   have qq1278 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1279 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1280 := Cash.Proof.both _ _ _ _ _ _ _ qq1279 qq944 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1281 := Cash.Proof.both _ _ _ _ _ _ _ qq1278 qq1280 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1283 := fun (qq1269 : Cash.L.D qq1270 3) => Cash.L.orClash _ _ _ _ qq1276 qq1277 (Cash.L.negD _ _ _ qq1281 qq1269)
   have qq1284 := @Cash.L.unpackD ℝ qq7 qq1270 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1283)
   have qq1285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159984, 0⟩) (⟨0, 159984, 0⟩) qq533 rfl
   have qq1286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 159984, 0⟩) (⟨0, 159984, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq1287 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 159984, 0⟩) (⟨159984, 0, 0⟩) qq1034 rfl
   have qq1288 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151)
   have qq1289 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 159984, 0⟩ qq151))
   have qq1290 := Cash.Proof.mulL _ _ _ _ _ _ qq1285 (Cash.Proof.mulL _ _ _ _ _ _ qq1287 qq1286 qq1288) qq1289
   have qq1293 := fun (qq1291 : Cash.L.D qq112 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq67) qq83 qq85 (Cash.Proof.left1 _ _ _ _ _ qq110 qq111) _ _ _ _
     (@Cash.L.topD ℝ qq7 qq67) qq88 qq107 qq1291 rfl
   have qq1294 := @Cash.L.unpackD ℝ qq7 qq112 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1293)
   have qq1295 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199680000, 0, 0⟩) (⟨3199680000, 0, 0⟩) qq922 rfl
   have qq1296 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨3199680000, 0, 0⟩) (⟨0, 19198080000, 0⟩) qq425 rfl
   have qq1297 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1298 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨3199680000, 0, 0⟩) (⟨0, 19198080000, 0⟩) qq1297 rfl
   have qq1299 := Cash.Proof.mulL _ _ _ _ _ _ qq1296 qq1298 (@Cash.Proof.aj ℝ _ _ _)
   have qq1300 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1301 := Cash.Proof.hmul _ _ _ _ _ qq1294 (@Cash.Proof.hpos ℝ qq7 (⟨3199680000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1295 qq1299 qq1300)
   have qq1302 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps))
   have qq1303 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151)
   have qq1304 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1305 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1302 qq1303) qq1304
   have qq1306 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have qq1307 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq1284 qq1290) qq1301 (Cash.Proof.left1 _ _ _ _ _ qq1305 qq1306)
   have qq1308 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps))
   have qq1309 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))
   have qq1310 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
   have qq1311 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1308 qq1309) qq1310
   have qq1312 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
   have qq1313 := @Cash.Proof.aj ℝ qq7 qq349 (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151)
   have qq1314 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node qq349 (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151))
   have qq1315 := Cash.Proof.both _ _ _ _ _ _ _ qq1312 qq1313 qq1314
   have qq1316 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1317 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node qq349 (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq570) 1 Cash.Proof.eps)))
   have qq1318 := Cash.Proof.both _ _ _ _ _ _ _ qq1315 qq1316 qq1317
   have qq1319 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq304) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1223)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node qq349 (Cash.Proof.leaf ⟨0, 159984, 0⟩ qq151))) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))))
   have qq1320 := Cash.Proof.both _ _ _ _ _ _ _ qq1311 qq1318 qq1319
   let qq1323 := Cash.Proof.pre (Cash.L.Lg qq566) 1 Cash.Proof.eps
   let qq1324 := Cash.Proof.node qq251 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1323))
   have qq1325 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq566
   have qq1326 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1323) qq251
   have qq1327 := @Cash.Proof.cLeaf ℝ qq7 qq1323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1328 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
   have qq1329 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
   have qq1330 := Cash.Proof.both _ _ _ _ _ _ _ qq245 (Cash.Proof.left1 _ _ _ _ _ qq1327 qq1328) qq1329
   have qq1331 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1325 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq435 qq584 qq1326 qq1330
   have qq1332 := @Cash.L.weaken ℝ _ qq434 1 3 rfl (Cash.L.refute _ _ qq586)
   have qq1333 := @Cash.Proof.cLeaf ℝ qq7 qq1323 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1334 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1335 := Cash.Proof.both _ _ _ _ _ _ _ qq1334 qq1333 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1336 := Cash.Proof.both _ _ _ _ _ _ _ qq248 qq1335 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1338 := fun (qq1322 : Cash.L.D qq1324 3) => Cash.L.orClash _ _ _ _ qq1331 qq1332 (Cash.L.negD _ _ _ qq1336 qq1322)
   have qq1339 := @Cash.L.unpackD ℝ qq7 qq1324 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1338)
   have qq1340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq1341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1323) rfl
   have qq1342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) qq446 rfl
   have qq1343 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)
   have qq1344 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323))
   have qq1345 := Cash.Proof.mulL _ _ _ _ _ _ qq1340 (Cash.Proof.mulL _ _ _ _ _ _ qq1342 qq1341 qq1343) qq1344
   have qq1349 := fun (qq1347 : Cash.L.D qq298 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq299 qq479 qq1201 (Cash.Proof.left0 _ _ _ _ _ qq1202 qq305) _ _ 5 7 qq1347 (Cash.L.refute _ _ qq1183) (Cash.L.negD _ _ 6 qq1200 qq1199)
     (@Cash.L.negD ℝ _ _ _ 7 (@Cash.Proof.both ℝ _ _ qq310 _ _ _ _ _ qq487 qq306 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.L.topD ℝ _ _)) rfl
   have qq1351 := fun (qq1346 : Cash.L.D qq311 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq299 qq300 qq302 (Cash.Proof.left0 _ _ _ _ _ qq303 qq305) _ _ 6 1 (Cash.L.refute _ _ qq1349) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq297
     (Cash.L.packD _ _ qq295)) (@Cash.L.negD ℝ _ qq311 _ 2 qq308 qq1346) rfl
   have qq1352 := @Cash.L.unpackD ℝ qq7 qq311 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1351)
   have qq1353 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1339 qq1345) qq1352 (@Cash.Proof.both ℝ _ _ _ qq309 qq310 _ _ _ (@Cash.Proof.aj ℝ _ _ qq309) (@Cash.Proof.left0 ℝ _ _ _ qq310 _ _ (@Cash.Proof.ajs ℝ _ _ qq310)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1356 := fun (qq1354 : Cash.L.D qq154 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58) qq148 qq153 _ _ 5 _ (@Cash.L.topD ℝ qq7 qq55)
     (Cash.L.refute _ _ qq124) qq147 qq1354 rfl
   have qq1357 := @Cash.L.unpackD ℝ qq7 qq154 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1356)
   have qq1358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99990000, 0, 0⟩) (⟨99990000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq1359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99990000, 0, 0⟩) (⟨0, 99990000, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq149) rfl
   have qq1360 := Cash.Proof.mulL _ _ _ _ _ _ qq1358 qq1359 (@Cash.Proof.aj ℝ _ _ _)
   have qq1361 := Cash.Proof.hmul _ _ _ _ _ qq1357 (@Cash.Proof.hpos ℝ qq7 (⟨99990000, 0, 0⟩) rfl) qq1360
   have qq1362 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151)
   have qq1363 := @Cash.Proof.aj ℝ qq7 qq310 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151))
   have qq1364 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323) (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149)
   have qq1365 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq310 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323))
   have qq1366 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1362 qq1363) qq1364 qq1365
   have qq1367 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq244) qq309) (Cash.Proof.node (Cash.Proof.node qq310 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)))
   have qq1368 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1353 qq1361 (Cash.Proof.left1 _ _ _ _ _ qq1366 qq1367)
   let qq1370 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) qq251) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq1371 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) qq251
   have qq1372 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1373 := Cash.Proof.both _ _ _ _ _ _ _ qq1372 qq245 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1374 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq1375 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq437 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq897 qq590 qq1371 (Cash.Proof.left0 _ _ _ _ _ qq1373 qq1374)
   have qq1376 := @Cash.L.weaken ℝ _ qq562 1 3 rfl (Cash.L.refute _ _ qq592)
   have qq1377 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1378 := Cash.Proof.both _ _ _ _ _ _ _ qq1377 qq248 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1379 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1380 := Cash.Proof.both _ _ _ _ _ _ _ qq1378 qq1379 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1382 := fun (qq1369 : Cash.L.D qq1370 3) => Cash.L.orClash _ _ _ _ qq1375 qq1376 (Cash.L.negD _ _ _ qq1380 qq1369)
   have qq1383 := @Cash.L.unpackD ℝ qq7 qq1370 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1382)
   have qq1384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq1385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) qq444 rfl
   have qq1386 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq244)
   have qq1387 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) qq903 rfl
   have qq1388 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq244)) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq562) 1 Cash.Proof.eps))
   have qq1389 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1385 qq1384 qq1386) qq1387 qq1388
   have qq1390 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq1148
   have qq1391 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1392 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1393 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1394 := Cash.L.sqLinked _ _ _ _ _ _ qq1390 qq450 qq1177 qq1391 (Cash.Proof.left1 _ _ _ _ _ qq1392 qq1393)
   have qq1395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) qq461 rfl
   have qq1396 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)
   have qq1397 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) qq1396 (@Eq.refl Bool true)
   have qq1398 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps))
   have qq1399 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1394)) (Cash.Proof.mulL _ _ _ _ _ _ qq1395 qq1397 qq1398)
   have qq1400 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1383 qq1389) qq1399 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1401 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1402 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1403 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq1404 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq37) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq35) qq215 qq1401 (Cash.Proof.left0 _ _ _ _ _ qq1402 qq1403)
   have qq1405 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1406 := Cash.Proof.both _ _ _ _ _ _ _ qq1402 qq1405 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1407 := Cash.L.negD _ _ 4 qq1406 (Cash.L.packD _ _ qq1404)
   have qq1408 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq471 rfl
   have qq1409 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq710 rfl
   have qq1410 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq1411 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1408 qq1409 qq1410) qq1407
   have qq1412 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1411
   have qq1413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1279872, 0⟩) (⟨0, 1279872, 0⟩) qq471 rfl
   have qq1414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1279872, 0⟩) (⟨639936, 0, 0⟩) qq710 rfl
   have qq1415 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))
   have qq1416 := Cash.Proof.heqMul _ _ _ qq1412 (Cash.Proof.mulL _ _ _ _ _ _ qq1413 qq1414 qq1415)
   have qq1417 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1400 qq1416 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1418 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1419 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1420 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))
   have qq1421 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) qq231 qq1418 (Cash.Proof.left1 _ _ _ _ _ qq1419 qq1420)
   have qq1422 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)
   have qq1423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19998, 0, 0⟩) (⟨19998, 0, 0⟩) qq1422 (@Eq.refl Bool true)
   have qq1424 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)
   have qq1425 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨19998, 0, 0⟩) (⟨0, 39996, 0⟩) qq1424 (@Eq.refl Bool true)
   have qq1426 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
   have qq1427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1421)) (Cash.Proof.mulL _ _ _ _ _ _ qq1423 qq1425 qq1426)
   have qq1428 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1417 qq1427 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1429 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1430 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1431 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1432 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq63) qq498 qq132 qq1429 (Cash.Proof.left1 _ _ _ _ _ qq1430 qq1431)
   have qq1433 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨399960000, 0, 0⟩) (⟨399960000, 0, 0⟩) qq505 rfl
   have qq1434 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)
   have qq1435 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨399960000, 0, 0⟩) (⟨0, 799920000, 0⟩) qq1434 (@Eq.refl Bool true)
   have qq1436 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1437 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1432)) (Cash.Proof.mulL _ _ _ _ _ _ qq1433 qq1435 qq1436)
   let qq1439 := Cash.Proof.pre (Cash.L.Lg qq1150) 1 Cash.Proof.eps
   let qq1440 := Cash.Proof.node qq251 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1223) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1439))
   have qq1441 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq1150
   have qq1442 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1223) qq251
   have qq1443 := @Cash.Proof.cLeaf ℝ qq7 qq1223 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1444 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1439)
   have qq1445 := Cash.Proof.both _ _ _ _ _ _ _ qq245 (Cash.Proof.left0 _ _ _ _ _ qq1443 qq1444) qq1444
   have qq1446 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1220 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq1441 qq1169 qq1442 qq1445
   have qq1447 := @Cash.L.weaken ℝ _ qq1150 1 3 rfl (Cash.L.refute _ _ qq1171)
   have qq1448 := @Cash.Proof.cLeaf ℝ qq7 qq1439 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1449 := Cash.Proof.both _ _ _ _ _ _ _ qq1226 qq1448 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1450 := Cash.Proof.both _ _ _ _ _ _ _ qq248 qq1449 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1452 := fun (qq1438 : Cash.L.D qq1440 3) => Cash.L.orClash _ _ _ _ qq1446 qq1447 (Cash.L.negD _ _ _ qq1450 qq1438)
   have qq1453 := @Cash.L.unpackD ℝ qq7 qq1440 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1452)
   have qq1454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq1455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1223) rfl
   have qq1456 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1439) rfl
   have qq1457 := Cash.Proof.mulL _ _ _ _ _ _ qq1455 qq1456 (@Cash.Proof.aj ℝ _ _ _)
   have qq1458 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))
   have qq1459 := Cash.Proof.heqMul _ _ _ qq1453 (Cash.Proof.mulL _ _ _ _ _ _ qq1454 qq1457 qq1458)
   have qq1460 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)
   have qq1461 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))
   have qq1462 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1463 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1460 qq1461) qq1462
   have qq1464 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)))
   have qq1465 := Cash.Proof.hadd _ _ _ _ _ qq1437 qq1459 (Cash.Proof.right1 _ _ _ _ _ qq1463 qq1464)
   have qq1466 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨0, 512, 0⟩) (⟨0, 16, 0⟩) (⟨0, 528, 0⟩) rfl
   have qq1467 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 528, 0⟩ qq244)
   have qq1468 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1439))
   have qq1469 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)))
   have qq1470 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1471 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))
   have qq1472 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1468 qq1469) qq1470 qq1471
   have qq1473 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 528, 0⟩ qq244)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))))
   have qq1474 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1466 qq1467) qq1472 qq1473
   have qq1475 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1428 qq1465 qq1474
   have qq1476 := @Cash.Proof.aj ℝ qq7 qq310 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223)
   have qq1477 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)))
   have qq1478 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq310 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨99990000, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1439))))
   have qq1479 := Cash.Proof.both _ _ _ _ _ _ _ qq1476 qq1477 qq1478
   have qq1480 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1481 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))
   have qq1482 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)
   have qq1483 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1480 qq1481) qq1482
   have qq1484 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node qq310 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1439))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323))
   have qq1485 := Cash.Proof.both _ _ _ _ _ _ _ qq1479 qq1483 qq1484
   have qq1486 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨0, 1024, 0⟩) (⟨0, 528, 0⟩) (⟨0, 1552, 0⟩) rfl
   have qq1487 := Cash.Proof.left0 _ _ _ _ _ qq1486 (@Cash.Proof.aj ℝ _ _ qq309)
   have qq1488 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244) qq309)
   have qq1489 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244) qq309)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node qq310 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1223)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq434) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.leaf ⟨0, 799920000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))
     (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)))
   have qq1490 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1487 qq1488) qq1485 qq1489
   have qq1491 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1368 qq1475 qq1490
   have qq1492 := @Cash.Proof.cLeaf ℝ qq7 qq304 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1493 := @Cash.Proof.cLeaf ℝ qq7 qq1223 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have qq1494 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps))
   have qq1495 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)
   have qq1496 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1493 qq1494) qq1495
   have qq1497 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374))
   have qq1498 := Cash.Proof.both _ _ _ _ _ _ _ qq1492 qq1496 qq1497
   have qq1499 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
   have qq1500 := @Cash.Proof.aLeaf ℝ qq7 qq151 (⟨0, 159984, 0⟩) (⟨99990000, 0, 0⟩) (⟨99830016, 0, 0⟩) rfl
   have qq1501 := @Cash.Proof.ajs ℝ qq7 qq349 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps))
   have qq1502 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf ⟨99830016, 0, 0⟩ qq151)
   have qq1503 := Cash.Proof.both _ _ _ _ _ _ _ qq1501 qq1500 qq1502
   have qq1504 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf ⟨99830016, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439)))
   have qq1505 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf ⟨99830016, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq1439))))
   have qq1506 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1498 qq1499) (Cash.Proof.right0 _ _ _ _ _ qq1503 qq1504) qq1505
   have qq1507 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1508 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1509 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have qq1510 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1507 qq1508) qq1509
   have qq1511 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))
   have qq1512 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))
   have qq1513 := Cash.Proof.both _ _ _ _ _ _ _ qq1510 qq1511 qq1512
   have qq1514 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)
   have qq1515 := Cash.Proof.both _ _ _ _ _ _ _ qq1506 (Cash.Proof.right0 _ _ _ _ _ qq1513 qq1514) (@Cash.Proof.aj ℝ _ _ _)
   have qq1516 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)))
   have qq1517 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851) (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244)
   have qq1518 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) qq309
   have qq1519 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) qq309)
   have qq1520 := Cash.Proof.both _ _ _ _ _ _ _ qq1516 (Cash.Proof.right0 _ _ _ _ _ qq1517 qq1518) qq1519
   have qq1521 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq657) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq244) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) qq309)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.leaf ⟨2048, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨3199680000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf
     ⟨99830016, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨19998, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨16, 0, 0⟩ qq1439))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 99990000, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 799920000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 19198080000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 39996, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1323)))
   have qq1522 := Cash.Proof.both _ _ _ _ _ _ _ qq1520 qq1515 qq1521
   have qq1524 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1525 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1526 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq149)
   have qq1527 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq60) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq58) qq137 qq1524 (Cash.Proof.left0 _ _ _ _ _ qq1525 qq1526)
   have qq1528 := @Cash.Proof.cLeaf ℝ qq7 qq149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1529 := Cash.Proof.both _ _ _ _ _ _ _ qq1525 qq1528 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1530 := Cash.L.negD _ _ 4 qq1529 (Cash.L.packD _ _ qq1527)
   have qq1531 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq149) rfl
   have qq1532 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq503 rfl
   have qq1533 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq149)
   have qq1534 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1532 qq1531 qq1533) qq1530
   have qq1535 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq149)) Cash.Proof.Kind.eq qq1534
   have qq1536 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 199980000, 0⟩) (⟨99990000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq149) rfl
   have qq1537 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 199980000, 0⟩) (⟨0, 199980000, 0⟩) qq503 rfl
   have qq1538 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149)
   have qq1539 := Cash.Proof.heqMul _ _ _ qq1535 (Cash.Proof.mulL _ _ _ _ _ _ qq1537 qq1536 qq1538)
   have qq1540 := @Cash.Proof.hpos ℝ qq7 (⟨50000000, 0, 34657358⟩) rfl
   have qq1541 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have qq1542 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1543 := Cash.L.log2Lower _ _ qq68 (Cash.Proof.left0 _ _ _ _ _ qq1541 qq1542)
   have qq1544 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1545 := Cash.Proof.both _ _ _ _ _ _ _ qq1541 qq1544 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1546 := Cash.L.negD _ _ 1 qq1545 (Cash.L.packD _ _ qq1543)
   have qq1547 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq1548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq425 rfl
   have qq1549 := Cash.Proof.mulL _ _ _ _ _ _ qq1547 qq1548 (@Cash.Proof.aj ℝ _ _ _)
   have qq1550 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have qq1551 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq1550 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1552 := Cash.L.negD _ _ _ qq1551 (Cash.L.posScaleD _ _ _ 2 qq1540 qq1549 qq1546)
   have qq1553 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1552
   have qq1554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (⟨0, 6383452201878962945452057521027, 2083324999999⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq1555 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (⟨368374993713685047118106, 0, 83332⟩) qq425 rfl
   have qq1556 := Cash.Proof.mulL _ _ _ _ _ _ qq1554 qq1555 (@Cash.Proof.aj ℝ _ _ _)
   have qq1557 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1558 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1559 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1560 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq65) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq63) qq129 qq1557 (Cash.Proof.left0 _ _ _ _ _ qq1558 qq1559)
   have qq1561 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1562 := Cash.Proof.both _ _ _ _ _ _ _ qq1558 qq1561 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1563 := Cash.L.negD _ _ 4 qq1562 (Cash.L.packD _ _ qq1560)
   have qq1564 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq920 rfl
   have qq1565 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1434 rfl
   have qq1566 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1567 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1564 qq1565 qq1566) qq1563
   have qq1568 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq63) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1567
   have qq1569 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599840000, 0⟩) (⟨0, 1599840000, 0⟩) qq920 rfl
   have qq1570 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1599840000, 0⟩) (⟨799920000, 0, 0⟩) qq1434 rfl
   have qq1571 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
   have qq1572 := Cash.Proof.heqMul _ _ _ qq1568 (Cash.Proof.mulL _ _ _ _ _ _ qq1569 qq1570 qq1571)
   have qq1573 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1574 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) qq1573 rfl
   have qq1575 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq1576 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) qq1575 rfl
   have qq1577 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
   have qq1578 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1579 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq68 qq77 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨5, 0, 0⟩) rfl) qq1574 qq1576 (Cash.Proof.left0 _ _ _ _ _ qq1577 qq1578) (@Eq.refl Bool true)
   have qq1580 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
   have qq1581 := Cash.Proof.both _ _ _ _ _ _ _ qq1577 qq1580 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1582 := Cash.L.negD _ _ 1 qq1581 (Cash.L.packD _ _ qq1579)
   have qq1583 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) qq425 rfl
   have qq1584 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) qq1297 rfl
   have qq1585 := Cash.Proof.mulL _ _ _ _ _ _ qq1583 qq1584 (@Cash.Proof.aj ℝ _ _ _)
   have qq1586 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 193492⟩) rfl) qq1585 qq1582
   have qq1587 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
   have qq1588 := Cash.Proof.both _ _ _ _ _ _ _ qq1544 qq1587 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1589 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq1588 qq1586)
   have qq1590 := @Cash.Proof.hpos ℝ qq7 (⟨3714694093246507, 0, 83332⟩) rfl
   have qq1591 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3714694093246507, 0, 83332⟩) (⟨0, 3714694093246507, 83332⟩) qq425 rfl
   have qq1592 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨3714694093246507, 0, 83332⟩) (⟨19198079999, 0, 0⟩) qq1297 rfl
   have qq1593 := Cash.Proof.mulL _ _ _ _ _ _ qq1591 qq1592 (@Cash.Proof.aj ℝ _ _ _)
   have qq1594 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1572 (Cash.Proof.hmul _ _ _ _ _ qq1589 qq1590 qq1593) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1595 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps))
   have qq1596 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨368374993713685047118106, 0, 83332⟩) (⟨0, 3714694093246507, 83332⟩)
     (⟨368374989998990953871599, 0, 83332⟩) rfl
   have qq1597 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨368374989998990953871599, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198079999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1598 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953871599, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198079999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have qq1599 := Cash.Proof.both _ _ _ _ _ _ _ qq1595 (Cash.Proof.right0 _ _ _ _ _ qq1596 qq1597) qq1598
   have qq1600 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1553 qq430 qq1556) qq1594 qq1599
   have qq1601 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1539 qq1600 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1602 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1603 := @Cash.Proof.cLeaf ℝ qq7 qq244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1604 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1605 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq1208 qq572 qq1602 (Cash.Proof.left0 _ _ _ _ _ qq1603 qq1604)
   have qq1606 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1607 := Cash.Proof.both _ _ _ _ _ _ _ qq1603 qq1606 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1608 := Cash.L.negD _ _ 4 qq1607 (Cash.L.packD _ _ qq1605)
   have qq1609 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq1610 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1216 rfl
   have qq1611 := @Cash.Proof.aj ℝ qq7 qq251 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1612 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1609 qq1610 qq1611) qq1608
   have qq1613 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq251 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1612
   have qq1614 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq244) rfl
   have qq1615 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) qq1216 rfl
   have qq1616 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq244) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
   have qq1617 := Cash.Proof.heqMul _ _ _ qq1613 (Cash.Proof.mulL _ _ _ _ _ _ qq1614 qq1615 qq1616)
   have qq1618 := @Cash.Proof.aLeaf ℝ qq7 qq1439 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1619 := @Cash.Proof.cLeaf ℝ qq7 qq1439 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1620 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps))
   have qq1621 := Cash.L.sqLinked _ _ _ _ _ _ qq1441 qq1390 qq1173 qq1618 (Cash.Proof.left0 _ _ _ _ _ qq1619 qq1620)
   have qq1622 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1623 := Cash.Proof.both _ _ _ _ _ _ _ qq1619 qq1622 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1624 := Cash.L.negD _ _ 4 qq1623 (Cash.L.packD _ _ qq1621)
   have qq1625 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1439) rfl
   have qq1626 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1396 rfl
   have qq1627 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1439) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps))
   have qq1628 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1625 qq1626 qq1627) qq1624
   have qq1629 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1439) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1628
   have qq1630 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1439) rfl
   have qq1631 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) qq1396 rfl
   have qq1632 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps))
   have qq1633 := Cash.Proof.heqMul _ _ _ qq1629 (Cash.Proof.mulL _ _ _ _ _ _ qq1630 qq1631 qq1632)
   have qq1634 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1635 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1636 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
   have qq1637 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) qq228 qq1634 (Cash.Proof.left0 _ _ _ _ _ qq1635 qq1636)
   have qq1638 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1639 := Cash.Proof.both _ _ _ _ _ _ _ qq1635 qq1638 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1640 := Cash.L.negD _ _ 4 qq1639 (Cash.L.packD _ _ qq1637)
   have qq1641 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1032 rfl
   have qq1642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1424 rfl
   have qq1643 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
   have qq1644 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1641 qq1642 qq1643) qq1640
   have qq1645 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
     (Cash.L.Lg qq26) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1644
   have qq1646 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 79992, 0⟩) (⟨0, 79992, 0⟩) qq1032 rfl
   have qq1647 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 79992, 0⟩) (⟨39996, 0, 0⟩) qq1424 rfl
   have qq1648 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
   have qq1649 := Cash.Proof.heqMul _ _ _ qq1645 (Cash.Proof.mulL _ _ _ _ _ _ qq1646 qq1647 qq1648)
   have qq1650 := Cash.Proof.hadd _ _ _ _ _ qq1633 qq1649 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1651 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1617 qq1650 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1652 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1653 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1654 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps))))
   have qq1655 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1652 qq1653) qq1654
   have qq1656 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953871599, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198079999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))
   have qq1657 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953871599, 0, 83332⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198079999, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))))
   have qq1658 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf
     ⟨368374989998990953871599, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨19198079999, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))))
   have qq1659 := Cash.Proof.both _ _ _ _ _ _ _ qq1655 (Cash.Proof.right1 _ _ _ _ _ qq1656 qq1657) qq1658
   have qq1660 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1601 qq1651 qq1659
   let qq1662 := Cash.Proof.node qq251 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619))
   have qq1663 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq1664 := Cash.Proof.both _ _ _ _ _ _ _ qq421 qq1663 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1665 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq619)
   have qq1666 := Cash.Proof.both _ _ _ _ _ _ _ qq245 (Cash.Proof.left0 _ _ _ _ _ qq1664 qq1665) qq1665
   have qq1667 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq1668 := Cash.L.assemble _ _ _ _ _ _ qq68 qq77 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨5, 0, 0⟩) rfl) qq1667 (@Cash.Proof.aj ℝ _ _ _)
   have qq1669 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq251
   have qq1670 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1668 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq19) qq621 qq359 qq1669 qq1666
   have qq1671 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1672 := Cash.Proof.both _ _ _ _ _ _ _ qq1544 qq1671 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1673 := Cash.Proof.both _ _ _ _ _ _ _ qq1672 qq623 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1674 := Cash.Proof.both _ _ _ _ _ _ _ qq248 qq1673 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1676 := fun (qq1661 : Cash.L.D qq1662 3) => Cash.L.orClash _ _ _ _ qq1670 (@Cash.L.posScaleD ℝ _ qq19 _ _ 3 (@Cash.Proof.hpos ℝ qq7 (⟨10, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ qq18 _ qq18 _ _ _ (@Cash.Proof.epsR ℝ qq7 qq18)
     (@Eq.refl Bool true)) (@Cash.L.weaken ℝ _ qq19 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ qq255))) (Cash.L.negD _ _ _ qq1674 qq1661)
   have qq1677 := @Cash.L.unpackD ℝ qq7 qq1662 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1676)
   have qq1678 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1679 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1680 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1323)
   have qq1681 := Cash.L.sqLinked _ _ _ _ _ _ qq1209 qq1325 qq580 qq1678 (Cash.Proof.left0 _ _ _ _ _ qq1679 qq1680)
   have qq1682 := Cash.Proof.both _ _ _ _ _ _ _ qq1679 qq1333 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1683 := Cash.L.negD _ _ 4 qq1682 (Cash.L.packD _ _ qq1681)
   have qq1684 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq1323) rfl
   have qq1685 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1214 rfl
   have qq1686 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1323)
   have qq1687 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1685 qq1684 qq1686) qq1683
   have qq1688 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1323)) Cash.Proof.Kind.eq qq1687
   have qq1689 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq1323) rfl
   have qq1690 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) qq1214 rfl
   have qq1691 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323)
   have qq1692 := Cash.Proof.heqMul _ _ _ qq1688 (Cash.Proof.mulL _ _ _ _ _ _ qq1690 qq1689 qq1691)
   have qq1693 := @Cash.Proof.aLeaf ℝ qq7 qq735 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1694 := @Cash.Proof.cLeaf ℝ qq7 qq735 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1695 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1696 := Cash.L.sqLinked _ _ _ _ _ _ qq738 qq992 qq326 qq1693 (Cash.Proof.left1 _ _ _ _ _ qq1694 qq1695)
   have qq1697 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq735) rfl
   have qq1698 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq998 rfl
   have qq1699 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)
   have qq1700 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1696)) (Cash.Proof.mulL _ _ _ _ _ _ qq1698 qq1697 qq1699)
   have qq1701 := Cash.Proof.hadd _ _ _ _ _ qq1692 qq1700 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1702 := @Cash.Proof.aj ℝ qq7 qq251 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1703 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))
   have qq1704 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)))
   have qq1705 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node
     (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))))
   have qq1706 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1703 qq1704) qq1705
   have qq1707 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq251 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf
     ⟨4, 0, 0⟩ qq735)))))
   have qq1708 := Cash.Proof.both _ _ _ _ _ _ _ qq1702 qq1706 qq1707
   have qq1709 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1677 qq1701 qq1708
   have qq1710 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1711 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1712 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) qq233 qq1710 (Cash.Proof.left0 _ _ _ _ _ qq1711 qq247)
   have qq1713 := @Cash.Proof.cLeaf ℝ qq7 qq246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1714 := Cash.Proof.both _ _ _ _ _ _ _ qq1711 qq1713 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1715 := Cash.L.negD _ _ 4 qq1714 (Cash.L.packD _ _ qq1712)
   have qq1716 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq246) rfl
   have qq1717 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1422 rfl
   have qq1718 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq246)
   have qq1719 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1717 qq1716 qq1718) qq1715
   have qq1720 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq246)) Cash.Proof.Kind.eq qq1719
   have qq1721 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 19998, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq246) rfl
   have qq1722 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 19998, 0⟩) (⟨0, 19998, 0⟩) qq1422 rfl
   have qq1723 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 19998, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246)
   have qq1724 := Cash.Proof.heqMul _ _ _ qq1720 (Cash.Proof.mulL _ _ _ _ _ _ qq1722 qq1721 qq1723)
   have qq1725 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1726 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1727 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))
   have qq1728 := Cash.L.sqLinked _ _ _ _ _ _ qq551 qq801 qq1157 qq1725 (Cash.Proof.left0 _ _ _ _ _ qq1726 qq1727)
   have qq1729 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1730 := Cash.Proof.both _ _ _ _ _ _ _ qq1726 qq1729 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1731 := Cash.L.negD _ _ 4 qq1730 (Cash.L.packD _ _ qq1728)
   have qq1732 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq602 rfl
   have qq1733 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq809 rfl
   have qq1734 := @Cash.Proof.aj ℝ qq7 qq547 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))
   have qq1735 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1732 qq1733 qq1734) qq1731
   have qq1736 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq547 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1735
   have qq1737 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) qq602 rfl
   have qq1738 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) qq809 rfl
   have qq1739 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps))
   have qq1740 := Cash.Proof.heqMul _ _ _ qq1736 (Cash.Proof.mulL _ _ _ _ _ _ qq1737 qq1738 qq1739)
   have qq1741 := @Cash.Proof.aLeaf ℝ qq7 qq151 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1742 := @Cash.Proof.cLeaf ℝ qq7 qq151 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq1743 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
   have qq1744 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq53) qq193 qq1741 (Cash.Proof.left0 _ _ _ _ _ qq1742 qq1743)
   have qq1745 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1746 := Cash.Proof.both _ _ _ _ _ _ _ qq1742 qq1745 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1747 := Cash.L.negD _ _ 4 qq1746 (Cash.L.packD _ _ qq1744)
   have qq1748 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq1749 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq701 rfl
   have qq1750 := @Cash.Proof.aj ℝ qq7 qq152 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
   have qq1751 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1748 qq1749 qq1750) qq1747
   have qq1752 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq152 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1751
   have qq1753 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81911808, 0⟩) (⟨0, 81911808, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq151) rfl
   have qq1754 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81911808, 0⟩) (⟨40955904, 0, 0⟩) qq701 rfl
   have qq1755 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
   have qq1756 := Cash.Proof.heqMul _ _ _ qq1752 (Cash.Proof.mulL _ _ _ _ _ _ qq1753 qq1754 qq1755)
   have qq1757 := Cash.Proof.hadd _ _ _ _ _ qq1740 qq1756 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq1758 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1724 qq1757 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq1759 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node qq251 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 256, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))
   have qq1760 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 19998, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq24) 1 Cash.Proof.eps)))
   have qq1761 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246)
     (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
   have qq1762 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)))
     (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq53) 1 Cash.Proof.eps)))))
   have qq1763 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 19998, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf
     ⟨4, 0, 0⟩ qq735))) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq53) 1 Cash.Proof.eps))))))
   have qq1764 := Cash.Proof.both _ _ _ _ _ _ _ qq1760 (Cash.Proof.left1 _ _ _ _ _ qq1761 qq1762) qq1763
   have qq1765 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)) (Cash.Proof.node qq251 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.leaf ⟨0, 19998, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619)
     (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))))))
   have qq1766 := Cash.Proof.both _ _ _ _ _ _ _ qq1759 qq1764 qq1765
   have qq1767 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1709 qq1758 qq1766
   have qq1768 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))
   have qq1769 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)))
   have qq1770 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨0, 8192, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8191, 0⟩) rfl
   have qq1771 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1772 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1773 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 8191, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))))
   have qq1774 := Cash.Proof.both _ _ _ _ _ _ _ qq1770 (Cash.Proof.left1 _ _ _ _ _ qq1771 qq1772) qq1773
   have qq1775 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8191, 0⟩ qq244) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))))
   have qq1776 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1768 qq1769) qq1774 qq1775
   have qq1777 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨368374989998990953871599, 0, 83332⟩) (⟨1, 0, 0⟩) (⟨368374989998990953954932, 0, 83332⟩) rfl
   have qq1778 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨19198079999, 0, 0⟩) (⟨1, 0, 0⟩) (⟨19198080000, 0, 0⟩) rfl
   have qq1779 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1780 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨368374989998990953954932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have qq1781 := Cash.Proof.both _ _ _ _ _ _ _ qq1777 (Cash.Proof.left1 _ _ _ _ _ qq1778 qq1779) qq1780
   have qq1782 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953954932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
   have qq1783 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953954932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))
   have qq1784 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1781 qq1782) qq1783
   have qq1785 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf ⟨368374989998990953954932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf
     ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))))
   have qq1786 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439) (Cash.Proof.leaf ⟨0, 19998, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))
   have qq1787 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19998, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439))
   have qq1788 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 19998, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439)))
   have qq1789 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1786 qq1787) qq1788
   have qq1790 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 81911808, 0⟩ qq151) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 19998, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq1439)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨99990000, 0, 0⟩ qq149) (Cash.Proof.node (Cash.Proof.leaf
     ⟨368374989998990953954932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨799920000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps))
     (Cash.Proof.leaf ⟨19198080000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨39996, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq619) (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1323) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735))) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))))
   have qq1791 := Cash.Proof.both _ _ _ _ _ _ _ qq1789 (Cash.Proof.right0 _ _ _ _ _ qq1784 qq1785) qq1790
   have qq1792 := Cash.Proof.both _ _ _ _ _ _ _ qq1776 qq1791 (@Cash.Proof.aj ℝ _ _ _)
   have qq1793 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1660 qq1767 qq1792
   have qq1794 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps)
   have qq1795 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))
   have qq1796 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))
   have qq1797 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))
   have qq1798 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf
     ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))
   have qq1799 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps)))
   have qq1800 := Cash.Proof.both _ _ _ _ _ _ _ qq1796 (Cash.Proof.left0 _ _ _ _ _ qq1797 qq1798) qq1799
   have qq1801 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6383452201878962945452057521027, 2083324999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps)))
     (Cash.Proof.leaf ⟨0, 1279872, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq484) (Cash.Proof.leaf ⟨0, 199980000, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 159984, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq546) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps))))
   have qq1802 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1794 qq1795) qq1800 qq1801
   have qq1803 := @Cash.Proof.aLeaf ℝ qq7 qq244 (⟨0, 1552, 0⟩) (⟨0, 8191, 0⟩) (⟨0, 9743, 0⟩) rfl
   have qq1804 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 9743, 0⟩ qq244) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
   have qq1805 := @Cash.Proof.ajs ℝ qq7 qq309 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1806 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq309) (Cash.Proof.leaf ⟨0, 79992, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
   have qq1807 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq309) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)))
   have qq1808 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1805 qq1806) qq1807
   have qq1809 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 9743, 0⟩ qq244) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1599840000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps))
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) qq309) (Cash.Proof.leaf ⟨0, 79992, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq28) 1 Cash.Proof.eps))))
   have qq1810 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1803 qq1804) qq1808 qq1809
   have qq1811 := Cash.Proof.both _ _ _ _ _ _ _ qq1802 qq1810 (@Cash.Proof.aj ℝ _ _ _)
   have qq1812 := @Cash.Proof.aLeaf ℝ qq7 qq151 (⟨99830016, 0, 0⟩) (⟨0, 81911808, 0⟩) (⟨17918208, 0, 0⟩) rfl
   have qq1813 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf ⟨17918208, 0, 0⟩ qq151)
   have qq1814 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨19998, 0, 0⟩) (⟨0, 19998, 0⟩) rfl
   have qq1815 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps)))
   have qq1816 := @Cash.Proof.cLeaf ℝ qq7 qq1439 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have qq1817 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1818 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
   have qq1819 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1814 qq1815) (Cash.Proof.left1 _ _ _ _ _ qq1816 qq1817) qq1818
   have qq1820 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf ⟨17918208, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
   have qq1821 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1812 qq1813) qq1819 qq1820
   have qq1822 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq568) 1 Cash.Proof.eps) (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have qq1823 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374)
   have qq1824 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq67) 1 Cash.Proof.eps)))
   have qq1825 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1822 qq1823) qq1824
   have qq1826 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq374) (Cash.Proof.node (Cash.Proof.leaf ⟨159984, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3199680000, 0, 0⟩
     (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps)) qq349) (Cash.Proof.leaf
     ⟨17918208, 0, 0⟩ qq151)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨639936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨399960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps))))
   have qq1827 := Cash.Proof.both _ _ _ _ _ _ _ qq1825 qq1821 qq1826
   have qq1828 := @Cash.Proof.cLeaf ℝ qq7 qq149 (⟨0, 99990000, 0⟩) (⟨99990000, 0, 0⟩) rfl
   have qq1829 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 19198080000, 0⟩) (⟨368374989998990953954932, 0, 83332⟩) (⟨368374988399157353314932, 0, 83332⟩) rfl
   have qq1830 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 19198080000, 0⟩) (⟨19198080000, 0, 0⟩) rfl
   have qq1831 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps) (⟨0, 799920000, 0⟩) (⟨799920000, 0, 0⟩) rfl
   have qq1832 := Cash.Proof.both _ _ _ _ _ _ _ qq1831 qq1830 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1833 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨368374988399157353314932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1834 := Cash.Proof.both _ _ _ _ _ _ _ qq1829 qq1832 qq1833
   have qq1835 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨368374988399157353314932, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq1836 := Cash.Proof.both _ _ _ _ _ _ _ qq1828 qq1834 qq1835
   have qq1837 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq570) 1 Cash.Proof.eps) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have qq1838 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq1148) 1 Cash.Proof.eps) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have qq1839 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨0, 39996, 0⟩) (⟨39996, 0, 0⟩) rfl
   have qq1840 := Cash.Proof.both _ _ _ _ _ _ _ qq1838 qq1839 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1841 := Cash.Proof.both _ _ _ _ _ _ _ qq1837 qq1840 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1842 := Cash.Proof.both _ _ _ _ _ _ _ qq1836 qq1841 qq1833
   have qq1843 := @Cash.Proof.cLeaf ℝ qq7 qq1323 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have qq1844 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)
   have qq1845 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)
   have qq1846 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1843 qq1844) qq1845
   have qq1847 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq619) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq735)) (Cash.Proof.node (Cash.Proof.leaf ⟨9999, 0, 0⟩ qq246) (Cash.Proof.node (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg qq800) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨40955904, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
   have qq1848 := Cash.Proof.both _ _ _ _ _ _ _ qq1842 (Cash.Proof.right0 _ _ _ _ _ qq1846 qq1847) (@Cash.Proof.aj ℝ _ _ _)
   have qq1849 := Cash.Proof.both _ _ _ _ _ _ _ qq1827 qq1848 (@Cash.Proof.aj ℝ _ _ _)
   have qq1850 := Cash.Proof.both _ _ _ _ _ _ _ qq1811 qq1849 (@Cash.Proof.aj ℝ _ _ _)
   have qq1852 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨199980000, 0, 0⟩) (⟨0, 199980000, 0⟩) rfl
   have qq1853 := Cash.Proof.both _ _ _ _ _ _ _ qq487 qq1852 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1854 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps) (⟨159984, 0, 0⟩) (⟨0, 159984, 0⟩) rfl
   have qq1855 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq546) 1 Cash.Proof.eps) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have qq1856 := Cash.Proof.both _ _ _ _ _ _ _ qq1854 qq1855 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1857 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq657) 1 Cash.Proof.eps) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have qq1858 := Cash.Proof.both _ _ _ _ _ _ _ qq1856 qq1857 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1859 := Cash.Proof.both _ _ _ _ _ _ _ qq1853 qq1858 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1860 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨6383452201878962945452057521027, 0, 2083324999999⟩) (⟨0, 6383452201878962945452057521027, 2083324999999⟩) rfl
   have qq1861 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have qq1862 := Cash.Proof.both _ _ _ _ _ _ _ qq1860 qq1861 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1863 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps) (⟨1279872, 0, 0⟩) (⟨0, 1279872, 0⟩) rfl
   have qq1864 := Cash.Proof.both _ _ _ _ _ _ _ qq1862 qq1863 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1865 := Cash.Proof.both _ _ _ _ _ _ _ qq1864 qq1859 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1866 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps) (⟨1599840000, 0, 0⟩) (⟨0, 1599840000, 0⟩) rfl
   have qq1867 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
   have qq1868 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq262 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq1869 := Cash.Proof.both _ _ _ _ _ _ _ qq1868 qq303 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1870 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨79992, 0, 0⟩) (⟨0, 79992, 0⟩) rfl
   have qq1871 := Cash.Proof.both _ _ _ _ _ _ _ qq1869 qq1870 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1872 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1866 qq1867) qq1871 qq1075
   have qq1873 := @Cash.Proof.cLeaf ℝ qq7 qq244 (⟨9743, 0, 0⟩) (⟨0, 9743, 0⟩) rfl
   have qq1874 := Cash.Proof.left0 _ _ _ _ _ qq1873 (@Cash.Proof.azl ℝ qq7 qq10)
   have qq1875 := Cash.Proof.both _ _ _ _ _ _ _ qq1874 qq1246 (@Cash.Proof.azr ℝ qq7 qq10)
   have qq1876 := @Cash.Proof.aj ℝ qq7 qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
   have qq1877 := Cash.Proof.both _ _ _ _ _ _ _ qq1875 qq1872 qq1876
   have qq1878 := Cash.Proof.both _ _ _ _ _ _ _ qq1865 qq1877 (@Cash.Proof.azl ℝ _ _)
   have qq1879 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq562) 1 Cash.Proof.eps) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have qq1880 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq17 2500 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq1881 := Cash.Proof.both _ _ _ _ _ _ _ qq1879 qq1880 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1882 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps) (⟨0, 639936, 0⟩) (⟨639936, 0, 0⟩) rfl
   have qq1883 := Cash.Proof.both _ _ _ _ _ _ _ qq1881 qq1882 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1884 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq57 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 399960000, 0⟩) (⟨399960000, 0, 0⟩) rfl
   have qq1885 := Cash.Proof.both _ _ _ _ _ _ _ qq1883 qq1884 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1886 := @Cash.Proof.cLeaf ℝ qq7 qq151 (⟨0, 17918208, 0⟩) (⟨17918208, 0, 0⟩) rfl
   have qq1887 := @Cash.Proof.cLeaf ℝ qq7 qq343 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq1888 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have qq1889 := Cash.Proof.both _ _ _ _ _ _ _ qq1888 qq1887 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1890 := Cash.Proof.both _ _ _ _ _ _ _ qq1889 qq1886 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1891 := Cash.Proof.both _ _ _ _ _ _ _ qq1890 qq1885 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1892 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 159984, 0⟩) (⟨159984, 0, 0⟩) rfl
   have qq1893 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps) (⟨0, 3199680000, 0⟩) (⟨3199680000, 0, 0⟩) rfl
   have qq1894 := Cash.Proof.both _ _ _ _ _ _ _ qq1892 qq1893 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1895 := Cash.Proof.both _ _ _ _ _ _ _ qq375 qq1894 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1896 := Cash.Proof.both _ _ _ _ _ _ _ qq1895 qq1891 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1897 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 368374988399157353314932, 83332⟩) (⟨368374988399157353314932, 0, 83332⟩) rfl
   have qq1898 := @Cash.Proof.cLeaf ℝ qq7 qq735 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq1899 := Cash.Proof.both _ _ _ _ _ _ _ qq628 qq1898 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1900 := @Cash.Proof.cLeaf ℝ qq7 qq246 (⟨0, 9999, 0⟩) (⟨9999, 0, 0⟩) rfl
   have qq1901 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq800) 1 Cash.Proof.eps) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have qq1902 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨0, 40955904, 0⟩) (⟨40955904, 0, 0⟩) rfl
   have qq1903 := Cash.Proof.both _ _ _ _ _ _ _ qq1901 qq1902 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1904 := Cash.Proof.both _ _ _ _ _ _ _ qq1900 qq1903 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1905 := Cash.Proof.both _ _ _ _ _ _ _ qq1899 qq1904 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1906 := Cash.Proof.both _ _ _ _ _ _ _ qq1897 qq1905 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1907 := Cash.Proof.both _ _ _ _ _ _ _ qq1896 qq1906 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq1908 := Cash.Proof.both _ _ _ _ _ _ _ qq1878 qq1907 (@Cash.Proof.azr ℝ _ _)
   have qq1911 := fun (qq1 : ¬qq4 * Pile.ramp x ≤ qq5) => have qq337 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq336 (@Cash.Proof.negLE ℝ _ _ qq5 qq1) :); have qq352 := (fun (qq267 : Cash.L.D qq268 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ qq269 qq338 qq340 (Cash.Proof.left0 _ _ _ _ _ qq342 qq344) _ _ 1 7 qq267 (Cash.L.refute _ _ qq323) (Cash.L.packD _ _ qq337) qq350 (@Eq.refl Bool true) :); have qq354 := (fun
     (qq261 : Cash.L.D qq263 6) => Cash.L.Product.conflict _ _ _ qq331 _ 5 _ qq261 (Cash.L.packD _ _ qq266) (Cash.L.refute _ _ qq352) (@Eq.refl Bool true) :); have qq356 := (fun (qq260 : Cash.L.D qq258 6) =>
     Cash.L.Product.conflict _ _ _ qq331 _ _ _ (Cash.L.refute _ _ qq354) qq260 (Cash.L.refute _ _ qq352) (@Eq.refl Bool true) :); have qq382 := (fun (qq256 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq257) 6) =>
     have qq379 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq7 (⟨10, 0, 0⟩) rfl) qq378 qq256 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq372 qq259 (Cash.Proof.left0 _ _ _ _ _ qq366 qq373)
     (Cash.Proof.left1 _ _ _ _ _ qq375 qq377) _ _ 5 _ qq379 (Cash.L.refute _ _ qq356) qq371 (@Cash.L.topD ℝ qq7 qq380) (@Eq.refl Bool true) :) :); have qq384 := (fun (qq15 : Cash.L.D qq14 6) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preR ℝ _ _ _ _ _ 1 (@Cash.Proof.epsR ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq255) qq15 (Cash.L.refute _ _ qq382) rfl :); have qq401 := (fun (qq13 : Cash.L.D qq8 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq14) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) qq394 qq398 _ _ 6 _ (Cash.L.refute _ _ qq384) qq13 (Cash.L.negD _ _ 5 qq392
     (Cash.L.packD _ _ qq389)) (@Cash.L.topD ℝ qq7 (Cash.Proof.node qq397 qq399)) (@Eq.refl Bool true) :); have qq417 := (fun (qq6 : Cash.L.D (Cash.Proof.node qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) 1) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ qq409 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) (Cash.Proof.left1 _ _ _ _ _ qq393 qq410) (Cash.Proof.left0 _ _ _ _ _ qq395 qq411) _ _ 5 2 qq412 (Cash.L.refute _ _ qq401)
     (Cash.L.packD _ _ qq408) (Cash.L.negD _ _ _ qq415 qq6) (@Eq.refl Bool true) :); have qq418 := (Cash.L.negD _ _ _ qq415 (Cash.L.refute _ _ qq417) :); have qq419 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq399 (Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq12)) Cash.Proof.Kind.ge qq418 :); have qq634 := (fun (qq618 : Cash.L.D qq620 3) => Cash.L.orClash _ _ _ _ qq627 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ qq7 (⟨10, 0, 0⟩) rfl) qq378 (@Cash.L.weaken ℝ _ _ 1 3
     (@Eq.refl Bool true) (Cash.L.refute _ _ qq382))) (Cash.L.negD _ _ _ qq632 qq618) :); have qq635 := (@Cash.L.unpackD ℝ qq7 qq620 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq634) :);
     have qq646 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq617 qq635 (Cash.Proof.both _ _ _ _ _ _ _ qq643 qq644 qq645) :); have qq684 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq646 qq671
     (Cash.Proof.left0 _ _ _ _ _ qq682 qq683) :); have qq694 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq509 qq684 qq693 :); have qq719 := (fun (qq716 : Cash.L.D qq717 6) =>
     Cash.L.Product.conflict _ _ _ qq329 _ 5 _ qq716 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq273)) (Cash.L.refute _ _ qq354) rfl :); have qq723 := (fun (qq721 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
     (Cash.Proof.pre qq262 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ qq273 _ 5 _ qq721 (@Cash.L.packD ℝ _ _ _ (@Cash.Proof.hsq ℝ _ qq275 _ qq326)) (Cash.L.refute _ _ qq719) rfl :); have qq725 := (fun
     (qq720 : Cash.L.D qq275 6) => Cash.L.Product.conflict _ _ _ qq326 _ _ _ qq720 (Cash.L.refute _ _ qq319) (Cash.L.refute _ _ qq723) rfl :); have qq727 := (fun (qq715 : Cash.L.D qq271 6) => Cash.L.Product.conflict _ _ _ qq321 _ _ _
     (Cash.L.refute _ _ qq719) (Cash.L.refute _ _ qq725) qq715 rfl :); have qq729 := (fun (qq714 : Cash.L.D (Cash.Proof.node qq348 qq349) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq269 qq338 qq340
     (Cash.Proof.left0 _ _ _ _ _ qq342 qq344) _ _ 1 6 (@Cash.L.topD ℝ qq7 qq268) (Cash.L.refute _ _ qq727) (Cash.L.packD _ _ qq337) (@Cash.L.negD ℝ _ _ _ 5 qq347 qq714) rfl :); have qq730 := (Cash.L.negD _ _ _ qq347
     (Cash.L.refute _ _ qq729) :); have qq731 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq341) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq343)) Cash.Proof.Kind.gt qq730 :); have qq732 := (Cash.Proof.hadd _ _ _ _ _ qq713 qq731
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq745 := (@Cash.L.weaken ℝ _ qq271 1 3 rfl (Cash.L.refute _ _ qq727) :); have qq746 := (fun
     (qq733 : Cash.L.D qq736 3) => Cash.L.orClash _ _ _ _ qq744 qq745 qq733 :); have qq747 := (@Cash.L.unpackD ℝ qq7 qq736 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq746) :);
     have qq753 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq732 qq747 (Cash.Proof.both _ _ _ _ _ _ _ qq750 qq751 qq752) :); have qq754 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq704 qq753 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq772 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq694 qq754 qq771 :); have qq799 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq477 qq772 qq798 :); have qq815 := (fun
     (qq813 : Cash.L.D qq380 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq372 qq259 (Cash.Proof.left0 _ _ _ _ _ qq366 qq373) (Cash.Proof.left1 _ _ _ _ _ qq375 qq377) _ _ 5 _ (@Cash.L.posScaleD ℝ _ _ _ _ 7 (@Cash.Proof.hpos ℝ qq7
     (⟨10, 0, 0⟩) rfl) qq378 (@Cash.L.topD ℝ _ _)) (Cash.L.refute _ _ qq356) qq371 qq813 rfl :); have qq816 := (@Cash.L.unpackD ℝ qq7 qq380 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq815) :);
     have qq817 := (Cash.Proof.hadd _ _ _ _ _ qq812 qq816 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq838 := (fun (qq836 : Cash.L.D
     (Cash.Proof.node qq397 qq399) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq14) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) qq394 qq398 _ _ 6 _ (Cash.L.refute _ _ qq384)
     (@Cash.L.topD ℝ qq7 qq8) (Cash.L.negD _ _ 5 qq392 (Cash.L.packD _ _ qq389)) qq836 rfl :); have qq839 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ qq397 qq399 _ qq10 _ _ _ qq629 qq395 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))
     (Cash.L.refute _ _ qq838) :); have qq840 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq396) qq10) Cash.Proof.Kind.ge qq839 :); have qq841 := (Cash.Proof.hadd _ _ _ _ _ qq835 qq840
     (@Cash.Proof.right1 ℝ _ _ qq10 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq10 _ _ (@Cash.Proof.aj ℝ _ _ qq10) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have qq847 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq825 qq841 (Cash.Proof.left0 _ _ _ _ _ qq845 qq846) :); have qq887 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq847 qq880
     (Cash.Proof.left0 _ _ _ _ _ qq885 qq886) :); have qq896 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq817 qq887 qq895 :); have qq915 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq896 qq906 qq914 :);
     have qq1095 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq915 qq1063 qq1094 :); have qq1142 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq799 qq1095 qq1141 :);
     have qq1241 := (@Cash.L.weaken ℝ _ qq268 1 3 rfl (Cash.L.refute _ _ qq352) :); have qq1250 := (fun (qq1239 : Cash.L.D qq1240 3) => Cash.L.orClash _ _ _ _ qq1248 qq1241 (Cash.L.negD _ _ _ qq1244 qq1239) :);
     have qq1251 := (@Cash.L.unpackD ℝ qq7 qq1240 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1250) :); have qq1259 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1238 qq1251 qq1258 :);
     have qq1268 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1207 qq1259 qq1267 :); have qq1321 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1268 qq1307 qq1320 :);
     have qq1523 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1321 qq1491 qq1522 :); have qq1851 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1523 qq1793 qq1850 :);
     have qq1909 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1142 qq1851 qq1908 :); have qq1910 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq419 qq1909 (@Cash.Proof.both ℝ _ qq399 _ qq10 _ _ _ _ qq395
     (@Cash.Proof.cLeaf ℝ _ qq12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq1910 :)
   exact Classical.byContradiction qq1911)

/-- Repeat noise through shard lift. -/
abbrev lift (u : Shard.Lift r s) : Receipt t s R where
  src := t.adjust s q.src
  dst i := t.adjust s (q.dst i)
  beam := q.beam
  mist i := u.copy (q.dst i) (q.mist i)

abbrev replace (m : ∀ i, Deck t.P.flow (q.dst i).Label) : Receipt t r R :=
  ⟨q.src,q.dst,q.beam,m⟩

lemma merit_replace {m} (h : ∀ i, m i ≤ q.mist i) (x) :
    q.merit x ≤ (q.replace m).merit x := by
  apply sub_le_sub _ le_rfl
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by (set_option backward.isDefEq.respectTransparency false in
                                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq6 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have qq7 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                           (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq4 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq5 qq6
                                         have qq8 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have qq10 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) qq8 qq9
                                         have qq11 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                         have qq12 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq13 := Cash.L.assemble _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.hpos ℝ qq3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨15625, 0, 0⟩) rfl) qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                         have qq14 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                         have qq15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq14 (@Eq.refl Bool true)
                                         have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq15
                                         have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.azl ℝ _ _)
                                         have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                         have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq21 (@Eq.refl Bool true)
                                         have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq25 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                         have qq26 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) qq24 qq25
                                         have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                         have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 1000000) qq27
                                         have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq28 (@Cash.Proof.ajs ℝ _ _ _)
                                         have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 (And.left (Dial.pay t.toDial))
                                         have qq31 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                         have qq32 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq21 rfl
                                         have qq36 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                         have qq37 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 qq36) (Cash.L.negD _ _ 5 qq33 (Cash.L.packD _ _ qq30))
                                         have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq39 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                         have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                         have qq43 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                         have qq44 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq43) (Cash.L.negD _ _ _ qq40 qq37)
                                         have qq45 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq46 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                         have qq47 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq50 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                           (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                           (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
                                         have qq52 := fun (qq1 : ¬0 ≤ 2 * t.I.L) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq23 := (Cash.L.posScaleD _ _ _ 2
                                           (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq22 (Cash.L.negD _ _ 1 qq20 (Cash.L.packD _ _ qq19)) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq13 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq23 qq26 qq44
                                              (Cash.L.negD _ _ _ qq49 qq50) rfl :)
                                         exact Classical.byContradiction qq52))
  refine Finset.expect_le_expect (fun i _ => ?_)
  exact div_le_div_of_nonneg_right
    (Deck.ent_mono (add_le_add_left (h i) _)) (t.E_pos r).le

lemma merit_congr {m} (h : ∀ i, m i = q.mist i) (x) :
    (q.replace m).merit x = q.merit x := by
  cases funext h
  rfl

lemma ask_lift (u : Shard.Lift r s) (i) (x : Deck t.P.flow q.src.Label)
    (y : (q.lift u).Entry) (h : y.pile ≤ u.copy q.src x) :
    (q.lift u).ask i y ≤ (q.mist i + x.map (q.rays i)).ent / t.E r := by
  have l : (q.lift u).ray i y ≤ u.copy (q.dst i) (q.mist i + x.map (q.rays i)) := by
    rw [u.copy_add,rays,u.copy_along q.src]
    exact add_le_add_right (Deck.map_mono _ h) _
  apply (div_le_div_of_nonneg_right (Deck.ent_mono l) (t.E_pos s).le).trans
  rw [u.copy_ent,u.E,mul_div_mul_left _ _ u.size_pos.ne']

lemma merit_copy (u : Shard.Lift r s) (x) :
    q.merit x ≤ (q.lift u).merit (x.copy u) := by
  rw [merit,merit,Pile.copy_ramp]
  apply sub_le_sub _ le_rfl
  rw [score,score,Pile.copy_e]
  apply sub_le_sub (add_le_add (neg_le_neg (x.copy_ht u)) le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by (set_option backward.isDefEq.respectTransparency false in
                                         have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq6 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                         have qq7 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                           (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq4 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq5 qq6
                                         have qq8 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                         have qq10 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) qq8 qq9
                                         have qq11 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                         have qq12 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq13 := Cash.L.assemble _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.hpos ℝ qq3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨15625, 0, 0⟩) rfl) qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                         have qq14 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                         have qq15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq14 (@Eq.refl Bool true)
                                         have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq15
                                         have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.azl ℝ _ _)
                                         have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                         have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq21 (@Eq.refl Bool true)
                                         have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq25 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                         have qq26 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) qq24 qq25
                                         have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                         have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 1000000) qq27
                                         have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq28 (@Cash.Proof.ajs ℝ _ _ _)
                                         have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 (And.left (Dial.pay t.toDial))
                                         have qq31 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                         have qq32 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq21 rfl
                                         have qq36 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                         have qq37 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 qq36) (Cash.L.negD _ _ 5 qq33 (Cash.L.packD _ _ qq30))
                                         have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq39 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                         have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                         have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                         have qq43 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                         have qq44 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq43) (Cash.L.negD _ _ _ qq40 qq37)
                                         have qq45 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq46 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                         have qq47 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                         have qq50 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                                           (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                           (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
                                         have qq52 := fun (qq1 : ¬0 ≤ 2 * t.I.L) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq23 := (Cash.L.posScaleD _ _ _ 2
                                           (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq22 (Cash.L.negD _ _ 1 qq20 (Cash.L.packD _ _ qq19)) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq13 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq23 qq26 qq44
                                              (Cash.L.negD _ _ _ qq49 qq50) rfl :)
                                         exact Classical.byContradiction qq52))
  exact Finset.expect_le_expect fun i _ =>
    q.ask_lift u i x.pile (x.copy u) (x.copy_pile u).1

lemma lift_trans {z} (u : Shard.Lift r s) (v : Shard.Lift s z) :
    (q.lift u).lift v = q.lift (u.trans v) := by
  unfold lift
  dsimp
  congr 1
  funext i
  exact u.copy_trans ..

lemma lift_one : q.lift (.one r) = q := by
  cases q
  unfold lift
  dsimp
  congr 1
  funext i
  exact Shard.Lift.copy_one ..

lemma lift_same {u v : Shard.Lift r s} (h : u.Same v) :
    q.lift u = q.lift v := by
  unfold lift
  congr 1
  funext i
  exact u.copy_same _ v h _

def scores : Set ℝ :=
  {m | ∃ (s : Shard) (u : Shard.Lift r s), m ∈ Set.range (q.lift u).merit}

lemma in_scores (x) : q.merit x ∈ q.scores :=
  ⟨_,.one r,q.lift_one.symm ▸ (Set.mem_range_self x : q.merit x ∈ Set.range q.merit)⟩

lemma nonempty_scores : q.scores.Nonempty :=
  ⟨_,q.in_scores (Pile.nil ..)⟩

/-- Supremum of merit (perturbed score) over all lifts and entries. -/
def award := sSup q.scores

lemma award_bound {m : ℝ}
    (h : ∀ {s : Shard} (u : Shard.Lift r s) (x), (q.lift u).merit x ≤ m) :
    q.award ≤ m := csSup_le q.nonempty_scores (by rintro _ ⟨s,u,x,rfl⟩; exact h u x)

lemma play (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _), q.award ≤ (q.lift u).merit x + δ := by
  obtain ⟨_,⟨s,u,x,rfl⟩,h⟩ :=
    exists_lt_of_lt_csSup q.nonempty_scores (sub_lt_self q.award pos)
  exact ⟨s,u,x,sub_le_iff_le_add.mp h.le⟩

variable (C : t.Rolling)
include C

lemma merit_upper (x) : q.merit x ≤ t.I.L * q.src.vol :=
  (q.merit_le_score x).trans ((q.score_le C x).trans (sub_le_self _ x.ht_nn))

lemma award_upper : q.award ≤ t.I.L * q.src.vol :=
  q.award_bound fun u x => (q.lift u).merit_upper C x

lemma le_award {m} (h : m ∈ q.scores) : m ≤ q.award := by
  apply le_csSup _ h
  refine ⟨t.I.L * q.src.vol, ?_⟩
  rintro _ ⟨s,u,x,rfl⟩
  exact (q.lift u).merit_upper C x

lemma merit_award (x) : q.merit x ≤ q.award :=
  q.le_award C (q.in_scores x)

lemma score_award (h : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.award + t.I.dust^5 :=
  (q.score_merit C h x).trans (add_le_add_left (q.merit_award C x) _)

lemma award_lift (u : Shard.Lift r s) : (q.lift u).award ≤ q.award :=
  (q.lift u).award_bound fun v x =>
    q.le_award C ⟨_,u.trans v,by rw [← lift_trans]; exact Set.mem_range_self x⟩

lemma award_replace {m} (h : ∀ i, m i ≤ q.mist i) : q.award ≤ (q.replace m).award :=
  q.award_bound fun u x =>
    le_trans (b := ((q.replace m).lift u).merit x)
      ((q.lift u).merit_replace (m := ((q.replace m).lift u).mist)
        (fun i => u.copy_mono _ (h i)) x)
      ((q.replace m).le_award C ⟨_,u,x,rfl⟩)

omit C in
/-- Finite simultaneous play with compatible lifts. -/
lemma play_all {J : Type} [Finite J] (q : J → Receipt t r R)
    (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s), ∀ j, ∃ x, (q j).award ≤ ((q j).lift u).merit x + δ := by
  choose s u x h using fun j => (q j).play δ pos
  obtain ⟨s',u',k⟩ := Shard.Lift.common u
  refine ⟨s',u',fun j => ?_⟩
  obtain ⟨v,w⟩ := k j
  rw [← (q j).lift_same w,← lift_trans]
  exact ⟨(x j).copy v,
    (h j).trans (add_le_add_left (((q j).lift (u j)).merit_copy v (x j)) _)⟩

/-- Near-winning packet; precision stronger than the needed absorption. -/
def Near (x) := q.award ≤ q.merit x + t.I.dust^64

lemma champion :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (q.lift u).Near x ∧ q.award ≤ (q.lift u).merit x + t.I.dust^64 := by
  obtain ⟨s,u,x,h⟩ := q.play _ (pow_pos (show 0 < t.I.dust from inv_pos.mpr (lt_of_lt_of_le (by norm_num) t.H_large)) 64)
  exact ⟨s,u,x,(q.award_lift C u).trans h,h⟩
