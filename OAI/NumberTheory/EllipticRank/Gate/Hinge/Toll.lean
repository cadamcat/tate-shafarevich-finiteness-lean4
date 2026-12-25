-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Bill
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Double

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow
variable {t : Theater} {r : Shard} {R : Inv.Roll}

namespace Bill
variable (q : Bill t r R)

abbrev paired := q.src.prod q.src

/-- Two test outputs (same roll), on the two halves of a paired label. -/
abbrev duo (i) : q.paired.Label × (q.fogs.Label × q.fogs.Label) →+
    (q.dst i).Label × (q.dst i).Label where
  toFun z := (q.eat i (((t.enlist _).symm z.1).1,z.2.1),
    q.eat i (((t.enlist _).symm z.1).2,z.2.2))
  map_zero' := Prod.ext (map_zero (q.eat i)) (map_zero (q.eat i))
  map_add' _ _ := by
    apply Prod.ext <;> funext <;> dsimp <;> rw [← map_add] <;> rfl

variable (x : Pile t r q.paired)

abbrev duoDeck (i) :=
  (x.pile.prod (q.haze.prod q.haze)).map (q.duo i)

lemma ray_duo (i) :
    (q.receipt.lift r.two).ray i x.stretch =
      (q.duoDeck x i).map (t.sheets _).toAddMonoidHom := by
  have m : (q.receipt.lift r.two).mist i =
      (r.two.copy q.fogs q.haze).map ((q.lift r.two).spray i) :=
    r.two.copy_along q.fogs (q.dst i) (q.fan i).toAddMonoidHom _
  rw [Receipt.ray,m,x.stretch_pile,t.sheet_copy,add_comm,Deck.map_map,Deck.map_map]
  rw [duoDeck,Deck.map_map]
  rw [Deck.prod_eq x.pile,Deck.add_map,Deck.map_map,Deck.map_map]
  congr 2 <;> apply AddMonoidHom.ext <;> intro z <;>
    funext ⟨⟨b,k⟩,j⟩ <;> cases b <;> rfl

lemma ask_duo (i) :
    (q.receipt.lift r.two).ask i x.stretch =
      (q.duoDeck x i).ent / t.E r / 2 := by
  rw [Receipt.ask,ray_duo,Deck.ent_map_eq _ (t.sheets _).injective,t.E_dbl,
    div_mul_eq_div_div_swap]

open scoped BigOperators in
set_option maxHeartbeats 4000000 in
/-- Double-shard competition limits ramp drop near optimum. -/
lemma squeeze (p : q.receipt.Entry) (C : t.Rolling) (near : q.receipt.Near p)
    (cost : x.ht ≤ 2*p.ht) (rate : 2*p.e ≤ x.e)
    (g : ℝ) (drop : x.ramp ≤ 2*p.ramp - g)
    (fee : ∀ i, (q.duoDeck x i).ent / t.E r ≤ 2*q.receipt.ask i p + t.I.dust^48) :
    g ≤ t.I.dust^8 := by
  have toll : (q.receipt.lift r.two).toll x.stretch ≤ q.receipt.toll p + t.I.dust^48 := by
    unfold Receipt.toll
    apply le_trans (b := 𝔼 i, (q.receipt.ask i p + t.I.dust^48)) _
      (by rw [Finset.expect_add_distrib]; simp)
    refine Finset.expect_le_expect fun i _ => ?_
    rw [ask_duo]
    linarith only [fee i, show 0 ≤ t.I.dust^48 by positivity]
  have m := ((q.receipt.lift r.two).merit_award C x.stretch).trans
    ((q.receipt.award_lift C r.two).trans near)
  rw [Receipt.merit,Receipt.merit,Receipt.score,Receipt.score,x.stretch_ht,x.stretch_e] at m
  have l : 0 ≤ t.I.L := by (set_option backward.isDefEq.respectTransparency false in
                            let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have qq3 := @Cash.L.linkAtom ℝ qq2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                            have qq4 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq5 := @Cash.Proof.aLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                            have qq6 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                              (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq3 (@Cash.Proof.hpos ℝ qq2 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq2 (⟨2, 0, 0⟩) rfl) qq4 qq5
                            have qq7 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq8 := @Cash.Proof.aLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                            have qq9 := Cash.L.assemble _ _ _ _ _ _ qq6 qq6 (@Cash.Proof.hpos ℝ qq2 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq2 (⟨8, 0, 0⟩) rfl) qq7 qq8
                            have qq10 := @Cash.L.linkAtom ℝ qq2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                            have qq11 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq12 := Cash.L.assemble _ _ _ _ _ _ qq9 qq10 (@Cash.Proof.hpos ℝ qq2 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq2 (⟨15625, 0, 0⟩) rfl) qq11 (@Cash.Proof.ajs ℝ _ _ _)
                            have qq13 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 t.I.L) qq13
                            have qq15 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                            have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq14 qq15
                            have qq18 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq20 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl)
                            have qq21 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl) qq19 qq20
                            have qq22 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                            have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq2 1000000) qq22
                            have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 t.I.L) qq23 (@Cash.Proof.ajs ℝ _ _ _)
                            have qq25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 (And.left (Dial.pay t.toDial))
                            have qq26 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                            have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq13 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                            have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq29 := @Cash.Proof.epsR ℝ qq2 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                            have qq30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq29 (@Eq.refl Bool true)
                            have qq31 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                            have qq32 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq28 qq30 qq31) (Cash.L.negD _ _ 5 qq27 (Cash.L.packD _ _ qq25))
                            have qq33 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq34 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                            have qq35 := Cash.Proof.both _ _ _ _ _ _ _ qq33 qq34 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                            have qq36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq2 Cash.Proof.eps) rfl
                            have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                            have qq38 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                            have qq39 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq36 qq37 qq38) (Cash.L.negD _ _ _ qq35 qq32)
                            have qq40 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq41 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                            have qq42 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq42 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                            have qq44 := Cash.Proof.both _ _ _ _ _ _ _ qq40 qq43 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                            have qq45 := @Cash.L.topD ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                              ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                              (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
                            have qq47 := fun (qq1 : ¬0 ≤ t.I.L) => have qq17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (Cash.Proof.negLE _ _ _ qq1) :);
                              (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq12 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) 2 _ _ 7 (Cash.L.negD _ _ 1 qq18
                                 (Cash.L.packD _ _ qq17)) qq21 qq39 (Cash.L.negD _ _ _ qq44 qq45) rfl :)
                            exact Classical.byContradiction qq47)
  have d : 0 < t.I.dust^8 := by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := t.toDial
                                 let qq3 := qq2.I
                                 let qq4 := Inv.Scale.dust qq3 ^ 8
                                 let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let qq7 := Inv.Scale.H qq3
                                 let qq8 := qq7⁻¹
                                 have qq11 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq7))
                                 let qq17 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                 have qq18 := @Cash.Proof.cLeaf ℝ qq6 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq7) qq18
                                 have qq20 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17)
                                 have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq19 qq20
                                 let qq25 : ℝ := Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps
                                 let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
                                 let qq28 : ℝ := Nat.cast qq2.N
                                 let qq29 := Cash.Proof.pre qq28 10000 Cash.Proof.eps
                                 let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
                                 let qq48 := Cash.Proof.pre qq28 1 Cash.Proof.eps
                                 let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
                                 let qq51 : ℝ := Nat.cast qq3.G
                                 let qq52 := Cash.Proof.pre qq51 10000 Cash.Proof.eps
                                 let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                 let qq71 := Cash.Proof.pre qq51 1 Cash.Proof.eps
                                 let qq72 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
                                 let qq74 := qq3.L
                                 let qq75 := Cash.Proof.pre qq74 32 Cash.Proof.eps
                                 let qq76 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq75
                                 let qq82 := Cash.Proof.pre qq74 1 Cash.Proof.eps
                                 let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq82
                                 have qq84 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                 have qq85 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq86 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have qq87 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                   (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq84 (@Cash.Proof.hpos ℝ qq6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq85 qq86
                                 have qq88 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq89 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have qq90 := Cash.L.assemble _ _ _ _ _ _ qq87 qq87 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq88 qq89
                                 have qq91 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                 have qq92 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq93 := Cash.L.assemble _ _ _ _ _ _ qq90 qq91 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq92 (@Cash.Proof.ajs ℝ _ _ _)
                                 have qq94 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have qq95 := Cash.Proof.left0 _ _ _ _ _ qq94 (@Cash.Proof.azl ℝ qq6 qq83)
                                 have qq96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq97 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                 have qq98 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq96 qq97
                                 have qq99 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                 have qq100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq99
                                 have qq101 := @Cash.Proof.ajs ℝ qq6 qq83 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                 have qq102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq74) qq100 qq101
                                 have qq103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq102 (And.left (Dial.pay qq2))
                                 have qq104 := @Cash.Proof.cLeaf ℝ qq6 qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq105 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq83 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ qq82) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq94 qq104 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq6 qq82) (@Eq.refl Bool true)
                                 have qq108 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq82)
                                 have qq109 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq106 qq107 qq108) (Cash.L.negD _ _ 5 qq105 (Cash.L.packD _ _ qq103))
                                 have qq110 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq111 := @Cash.Proof.cLeaf ℝ qq6 qq82 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have qq112 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq82) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                   ⟨1, 0, 999999⟩ qq82) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq110 qq111 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                 have qq114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq82) rfl
                                 have qq115 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq83
                                 have qq116 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq82) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                   ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq83 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq83) qq113 qq114 qq115
                                 have qq117 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq116 (Cash.L.negD _ _ _ qq112 qq109)
                                 have qq118 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq119 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 let qq120 := Cash.Proof.pre (Cash.L.Lg qq83) 1 Cash.Proof.eps
                                 have qq121 := @Cash.Proof.cLeaf ℝ qq6 qq120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq122 := Cash.Proof.both _ _ _ _ _ _ _ qq121 qq119 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq123 := Cash.Proof.both _ _ _ _ _ _ _ qq118 qq122 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq124 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ qq120) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                 have qq126 := fun (qq81 : Cash.L.D qq83 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq83) qq93 qq95 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                   (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq81 qq98 qq117
                                   (Cash.L.negD _ _ _ qq123 qq124) rfl
                                 have qq128 := fun (qq80 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq74 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq74 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq126) (Cash.L.refute _ _ qq126) qq80 rfl
                                 have qq130 := fun (qq79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq74 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq74 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq128) (Cash.L.refute _ _ qq128) qq79 rfl
                                 have qq132 := fun (qq78 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq74 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq74 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq130) (Cash.L.refute _ _ qq130) qq78 rfl
                                 have qq134 := fun (qq77 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq74 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq74 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq132) (Cash.L.refute _ _ qq132) qq77 rfl
                                 have qq136 := fun (qq73 : Cash.L.D qq76 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq75 _ _ _ (@Cash.Proof.preB ℝ _ qq74 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                   (Cash.L.refute _ _ qq134) (Cash.L.refute _ _ qq134) qq73 rfl
                                 have qq137 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq74)
                                 have qq138 := Cash.Proof.preB qq74 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
                                 have qq140 := Cash.Proof.preB qq74 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 rfl
                                 have qq142 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq137 qq139) qq141
                                 have qq143 := Cash.Proof.preB qq74 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq143 rfl
                                 have qq145 := Cash.Proof.preB qq74 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq145 rfl
                                 have qq147 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq142 qq144) qq146
                                 have qq148 := Cash.Proof.preB qq74 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq148 rfl
                                 have qq150 := @Cash.Proof.cLeaf ℝ qq6 qq75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq151 := @Cash.Proof.normNeg ℝ _ (qq74 ^ 32 :) qq76 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq75) (Cash.Proof.powDouble _ _ _ _ qq147 qq149) qq150
                                 have qq152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq51) qq151 (@Cash.Proof.ajs ℝ _ qq72 _)
                                 have qq153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq152 (And.left (And.right (Dial.pay qq2)))
                                 have qq154 := @Cash.Proof.cLeaf ℝ qq6 qq75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq155 := @Cash.Proof.cLeaf ℝ qq6 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq156 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq75) qq72 qq76 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq71) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq154 qq155 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq157 := @Cash.Proof.cLeaf ℝ qq6 qq71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq158 := @Cash.Proof.both ℝ _ qq76 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq71) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq75) qq72 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq150 qq157 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq159 := Cash.L.negD _ _ 6 qq158 (Cash.L.negD _ _ 5 qq156 (Cash.L.packD _ _ qq153))
                                 have qq160 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq75) qq72 qq76 Cash.Proof.z qq72 qq154 (@Cash.Proof.azl ℝ qq6 qq72)
                                 let qq161 := Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps
                                 have qq162 := @Cash.Proof.cLeaf ℝ qq6 qq161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq163 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps)
                                 have qq164 := Cash.Proof.left1 _ _ _ _ _ qq162 (@Cash.Proof.azr ℝ qq6 qq163)
                                 have qq165 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq163 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq161))
                                 have qq167 := fun (qq70 : Cash.L.D qq72 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq72)
                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq76) qq160 qq164 _ _ 5 _ qq70 (Cash.L.refute _ _ qq136) qq159 qq165 (@Eq.refl Bool true)
                                 have qq169 := fun (qq69 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq167) (Cash.L.refute _ _ qq167) qq69 rfl
                                 have qq171 := fun (qq68 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq169) (Cash.L.refute _ _ qq169) qq68 rfl
                                 have qq173 := fun (qq67 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq171) (Cash.L.refute _ _ qq171) qq67 rfl
                                 have qq175 := fun (qq66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq173) (Cash.L.refute _ _ qq167) qq66 rfl
                                 have qq177 := fun (qq65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq175) (Cash.L.refute _ _ qq175) qq65 rfl
                                 have qq179 := fun (qq64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq177) (Cash.L.refute _ _ qq167) qq64 rfl
                                 have qq181 := fun (qq63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq179) (Cash.L.refute _ _ qq179) qq63 rfl
                                 have qq183 := fun (qq62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq181) (Cash.L.refute _ _ qq167) qq62 rfl
                                 have qq185 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq183) (Cash.L.refute _ _ qq183) qq61 rfl
                                 have qq187 := fun (qq60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq185) (Cash.L.refute _ _ qq185) qq60 rfl
                                 have qq189 := fun (qq59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq187) (Cash.L.refute _ _ qq187) qq59 rfl
                                 have qq191 := fun (qq58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq189) (Cash.L.refute _ _ qq189) qq58 rfl
                                 have qq193 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq191) (Cash.L.refute _ _ qq167) qq57 rfl
                                 have qq195 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq193) (Cash.L.refute _ _ qq193) qq56 rfl
                                 have qq197 := fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq195) (Cash.L.refute _ _ qq195) qq55 rfl
                                 have qq199 := fun (qq54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq51 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq51 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq197) (Cash.L.refute _ _ qq197) qq54 rfl
                                 have qq201 := fun (qq50 : Cash.L.D qq53 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq52 _ _ _ (@Cash.Proof.preB ℝ _ qq51 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                   (Cash.L.refute _ _ qq199) (Cash.L.refute _ _ qq199) qq50 rfl
                                 have qq202 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq51)
                                 have qq203 := Cash.Proof.preB qq51 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
                                 have qq205 := Cash.Proof.preB qq51 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq205 rfl
                                 have qq207 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq202 qq204) qq206
                                 have qq208 := Cash.Proof.preB qq51 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq208 rfl
                                 have qq210 := Cash.Proof.preB qq51 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq210 rfl
                                 have qq212 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq207 qq209) (@Cash.Proof.normAtom ℝ qq6 qq51) qq211
                                 have qq213 := Cash.Proof.preB qq51 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq213 rfl
                                 have qq215 := Cash.Proof.preB qq51 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq215 rfl
                                 have qq217 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq212 qq214) (@Cash.Proof.normAtom ℝ qq6 qq51) qq216
                                 have qq218 := Cash.Proof.preB qq51 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq218 rfl
                                 have qq220 := Cash.Proof.preB qq51 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq220 rfl
                                 have qq222 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq217 qq219) (@Cash.Proof.normAtom ℝ qq6 qq51) qq221
                                 have qq223 := Cash.Proof.preB qq51 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq223 rfl
                                 have qq225 := Cash.Proof.preB qq51 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq225 rfl
                                 have qq227 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq222 qq224) qq226
                                 have qq228 := Cash.Proof.preB qq51 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq228 rfl
                                 have qq230 := Cash.Proof.preB qq51 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq230 rfl
                                 have qq232 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq227 qq229) qq231
                                 have qq233 := Cash.Proof.preB qq51 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq233 rfl
                                 have qq235 := Cash.Proof.powSucc _ _ _ _ _ qq232 (@Cash.Proof.normAtom ℝ qq6 qq51) qq234
                                 have qq236 := Cash.Proof.preB qq51 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq236 rfl
                                 have qq238 := Cash.Proof.preB qq51 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq238 rfl
                                 have qq240 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq235 qq237) qq239
                                 have qq241 := Cash.Proof.preB qq51 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq241 rfl
                                 have qq243 := Cash.Proof.preB qq51 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq243 rfl
                                 have qq245 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq240 qq242) qq244
                                 have qq246 := @Cash.Proof.cLeaf ℝ qq6 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq247 := @Cash.Proof.normNeg ℝ _ (qq51 ^ 10000 :) qq53 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq245 qq246
                                 have qq248 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq28) qq247 (@Cash.Proof.ajs ℝ _ qq49 _)
                                 have qq249 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                 have qq250 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq248 qq249
                                 have qq251 := @Cash.Proof.cLeaf ℝ qq6 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq252 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq253 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq49 qq53 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq251 qq252 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq254 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq255 := @Cash.Proof.both ℝ _ qq53 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq49 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq246 qq254 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq256 := Cash.L.negD _ _ 6 qq255 (Cash.L.negD _ _ 5 qq253 (Cash.L.packD _ _ qq250))
                                 have qq257 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq49 qq53 Cash.Proof.z qq49 qq251 (@Cash.Proof.azl ℝ qq6 qq49)
                                 let qq258 := Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps
                                 have qq259 := @Cash.Proof.cLeaf ℝ qq6 qq258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq260 := Cash.Proof.pre (Cash.L.Lg qq49) 1 Cash.Proof.eps
                                 have qq261 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq260)
                                 have qq262 := @Cash.Proof.cLeaf ℝ qq6 qq258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq263 := @Cash.Proof.cLeaf ℝ qq6 qq260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq264 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq258) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq260) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq258) (Cash.Proof.leaf
                                   ⟨1, 0, 0⟩ qq260) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq262 qq263 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq265 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq258) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq260))
                                 have qq267 := fun (qq47 : Cash.L.D qq49 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq49) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq53) qq257
                                   (Cash.Proof.left0 _ _ _ _ _ qq259 qq261) _ _ 5 7 qq47 (Cash.L.refute _ _ qq201) qq256 (Cash.L.negD _ _ _ qq264 qq265) (@Eq.refl Bool true)
                                 have qq269 := fun (qq46 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq267) (Cash.L.refute _ _ qq267) qq46 rfl
                                 have qq271 := fun (qq45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq269) (Cash.L.refute _ _ qq269) qq45 rfl
                                 have qq273 := fun (qq44 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq271) (Cash.L.refute _ _ qq271) qq44 rfl
                                 have qq275 := fun (qq43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq273) (Cash.L.refute _ _ qq267) qq43 rfl
                                 have qq277 := fun (qq42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq275) (Cash.L.refute _ _ qq275) qq42 rfl
                                 have qq279 := fun (qq41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq277) (Cash.L.refute _ _ qq267) qq41 rfl
                                 have qq281 := fun (qq40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq279) (Cash.L.refute _ _ qq279) qq40 rfl
                                 have qq283 := fun (qq39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq281) (Cash.L.refute _ _ qq267) qq39 rfl
                                 have qq285 := fun (qq38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq283) (Cash.L.refute _ _ qq283) qq38 rfl
                                 have qq287 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq285) (Cash.L.refute _ _ qq285) qq37 rfl
                                 have qq289 := fun (qq36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq287) (Cash.L.refute _ _ qq287) qq36 rfl
                                 have qq291 := fun (qq35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq289) (Cash.L.refute _ _ qq289) qq35 rfl
                                 have qq293 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq291) (Cash.L.refute _ _ qq267) qq34 rfl
                                 have qq295 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq293) (Cash.L.refute _ _ qq293) qq33 rfl
                                 have qq297 := fun (qq32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq295) (Cash.L.refute _ _ qq295) qq32 rfl
                                 have qq299 := fun (qq31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq28 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                   (@Cash.Proof.preB ℝ _ qq28 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq297) (Cash.L.refute _ _ qq297) qq31 rfl
                                 have qq301 := fun (qq27 : Cash.L.D qq30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq29 _ _ _ (@Cash.Proof.preB ℝ _ qq28 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                   (Cash.L.refute _ _ qq299) (Cash.L.refute _ _ qq299) qq27 rfl
                                 have qq302 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq28)
                                 have qq303 := Cash.Proof.preB qq28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                 have qq305 := Cash.Proof.preB qq28 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq305 rfl
                                 have qq307 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq302 qq304) qq306
                                 have qq308 := Cash.Proof.preB qq28 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq308 rfl
                                 have qq310 := Cash.Proof.preB qq28 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq310 rfl
                                 have qq312 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq307 qq309) (@Cash.Proof.normAtom ℝ qq6 qq28) qq311
                                 have qq313 := Cash.Proof.preB qq28 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 rfl
                                 have qq315 := Cash.Proof.preB qq28 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq315 rfl
                                 have qq317 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq312 qq314) (@Cash.Proof.normAtom ℝ qq6 qq28) qq316
                                 have qq318 := Cash.Proof.preB qq28 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq318 rfl
                                 have qq320 := Cash.Proof.preB qq28 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq320 rfl
                                 have qq322 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq317 qq319) (@Cash.Proof.normAtom ℝ qq6 qq28) qq321
                                 have qq323 := Cash.Proof.preB qq28 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq323 rfl
                                 have qq325 := Cash.Proof.preB qq28 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq325 rfl
                                 have qq327 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq322 qq324) qq326
                                 have qq328 := Cash.Proof.preB qq28 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq328 rfl
                                 have qq330 := Cash.Proof.preB qq28 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq330 rfl
                                 have qq332 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq327 qq329) qq331
                                 have qq333 := Cash.Proof.preB qq28 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq333 rfl
                                 have qq335 := Cash.Proof.powSucc _ _ _ _ _ qq332 (@Cash.Proof.normAtom ℝ qq6 qq28) qq334
                                 have qq336 := Cash.Proof.preB qq28 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq336 rfl
                                 have qq338 := Cash.Proof.preB qq28 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq338 rfl
                                 have qq340 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq335 qq337) qq339
                                 have qq341 := Cash.Proof.preB qq28 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq341 rfl
                                 have qq343 := Cash.Proof.preB qq28 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq343 rfl
                                 have qq345 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq340 qq342) qq344
                                 have qq346 := @Cash.Proof.cLeaf ℝ qq6 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq347 := @Cash.Proof.normNeg ℝ _ (qq28 ^ 10000 :) qq30 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29) qq345 qq346
                                 have qq348 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast qq2.n)) qq347 (@Cash.Proof.ajs ℝ _ qq26 _)
                                 have qq349 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                 have qq350 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq348 (And.left qq349)
                                 have qq351 := @Cash.Proof.cLeaf ℝ qq6 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq352 := @Cash.Proof.cLeaf ℝ qq6 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq353 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29) qq26 qq30 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq25) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq351 qq352 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq354 := @Cash.Proof.cLeaf ℝ qq6 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq355 := @Cash.Proof.both ℝ _ qq30 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq25) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29) qq26 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq346 qq354 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                 have qq356 := Cash.L.negD _ _ 6 qq355 (Cash.L.negD _ _ 5 qq353 (Cash.L.packD _ _ qq350))
                                 have qq357 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29) qq26 qq30 Cash.Proof.z qq26 qq351 (@Cash.Proof.azl ℝ qq6 qq26)
                                 let qq358 := Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps
                                 have qq359 := @Cash.Proof.cLeaf ℝ qq6 qq358 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let qq360 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)
                                 have qq361 := Cash.Proof.left1 _ _ _ _ _ qq359 (@Cash.Proof.azr ℝ qq6 qq360)
                                 have qq362 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq360 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq358))
                                 have qq364 := fun (qq24 : Cash.L.D qq26 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26)
                                   (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq30) qq357 qq361 _ _ 5 _ qq24 (Cash.L.refute _ _ qq301) qq356 qq362 (@Eq.refl Bool true)
                                 have qq365 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq7 _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq7) (@Cash.Proof.normNeg ℝ _ _ qq26 _ (@Cash.Proof.normAtom ℝ qq6
                                   (Nat.cast qq2.n)) qq352) (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right qq349))
                                 have qq366 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ qq26 _ _ _ _ qq354 qq18 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.packD _ _ qq365)
                                 have qq367 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq7) (@Cash.Proof.normAtom ℝ qq6 (Real.log qq7))
                                 have qq368 := @Cash.Proof.cLeaf ℝ qq6 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq369 := @Cash.Proof.left1 ℝ _ qq26 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq17) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) Cash.Proof.z qq26 qq368 (@Cash.Proof.azr ℝ qq6 qq26)
                                 let qq370 := Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps
                                 have qq371 := @Cash.Proof.cLeaf ℝ qq6 qq370 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq372 := Cash.Proof.left1 _ _ _ _ _ qq371 (@Cash.Proof.azr ℝ qq6 qq360)
                                 have qq373 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq360 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq370))
                                 have qq375 := fun (qq23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26) qq367 qq369 qq372 _ _ 6 _
                                   (Cash.L.refute _ _ qq364) qq23 qq366 qq373 (@Eq.refl Bool true)
                                 have qq377 := fun (qq16 : qq7 ≤ 0) => have qq22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq21 qq16 :); have qq376 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq22) (Cash.L.negD _ _ _ qq18
                                   (Cash.L.refute _ _ qq375)) :); (Cash.L.botD _ qq376 :)
                                 have qq378 := fun (qq10 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 1 Cash.Proof.eps)) 6) => have qq15 := (fun (qq12 : 0 < qq7⁻¹) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                   (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq7 qq7 _ _ (@Cash.Proof.normAtom ℝ _ qq7) (@Cash.Proof.normAtom ℝ _ qq7) (@Cash.Proof.normAtom ℝ _ qq8)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                   (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) qq12 :); have qq14 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq13) qq10 :); (Cash.L.botD _ qq14 :) :);
                                   (Or.elim (And.left qq11) qq15 qq377 :)
                                 have qq380 := fun (qq9 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 1 1
                                   (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq378) (Cash.L.refute _ _ qq378) qq9 rfl
                                 have qq382 := fun (qq5 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 2 2
                                   (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq380) (Cash.L.refute _ _ qq380) qq5 rfl
                                 have qq383 := Cash.Proof.preB qq8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq383 rfl
                                 have qq385 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq8)
                                 have qq386 := Cash.Proof.preB qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq386 rfl
                                 have qq388 := Cash.Proof.preB qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                 have qq389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq388 rfl
                                 have qq390 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq385 qq387) qq389
                                 let qq391 := Cash.Proof.pre qq8 8 Cash.Proof.eps
                                 have qq392 := @Cash.Proof.cLeaf ℝ qq6 qq391 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq393 := Cash.Proof.normNeg qq4 _ _ (Cash.Proof.powDouble _ _ _ _ qq390 qq384) qq392
                                 have qq394 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq393 (@Cash.Proof.azl ℝ _ _)
                                 have qq396 := @Cash.Proof.cLeaf ℝ qq6 qq391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq399 := fun (qq1 : ¬0 < qq4) => have qq395 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq394 (Cash.Proof.negLT _ _ _ qq1) :); have qq397 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _
                                   (Cash.Proof.hsq _ _ qq384)) (Cash.L.negD _ _ 5 qq396 (Cash.L.packD _ _ qq395)) :);
                                   (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ _ _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq382) (Cash.L.refute _ _ qq382) qq397 rfl :)
                                 exact Classical.byContradiction qq399)
  apply le_of_mul_le_mul_left _ d
  have b : 2*t.I.dust^64 + 4*t.I.L*t.I.dust^48 ≤ t.I.dust^8 * t.I.dust^8 := by (set_option backward.isDefEq.respectTransparency false in
                                                                                have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let qq3 := t.toDial
                                                                                let qq4 := qq3.I
                                                                                let qq5 := Inv.Scale.dust qq4
                                                                                let qq6 := qq5 ^ 64
                                                                                have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                                let qq8 := qq4.L
                                                                                let qq9 := qq5 ^ 48
                                                                                let qq10 := qq5 ^ 8
                                                                                let qq11 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                have qq12 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                have qq13 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                                have qq14 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                have qq15 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq14 rfl
                                                                                have qq16 := @Cash.Proof.epsL ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                have qq17 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq16 (@Eq.refl Bool true)
                                                                                have qq18 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩)
                                                                                  (⟨248776, 0, 0⟩) rfl
                                                                                have qq19 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq20 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq12 qq13 (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq11 (⟨15625, 0, 0⟩) rfl) qq15 qq17
                                                                                  (Cash.Proof.left0 _ _ _ _ _ qq18 qq19) (@Eq.refl Bool true)
                                                                                have qq21 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩)
                                                                                  (⟨0, 17857, 0⟩) rfl
                                                                                have qq22 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq21 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq23 := @Cash.Proof.epsR ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                have qq24 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) qq23 rfl
                                                                                have qq25 := @Cash.Proof.epsR ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                have qq26 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) qq25 (@Eq.refl Bool true)
                                                                                have qq27 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                  (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq28 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq24 qq26 qq27) (Cash.L.negD _ _ 1 qq22
                                                                                  (Cash.L.packD _ _ qq20))
                                                                                have qq29 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq30 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩)
                                                                                  (⟨17857, 0, 248775⟩) rfl
                                                                                have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq30 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq32 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq31 qq28)
                                                                                have qq33 := @Cash.Proof.hpos ℝ qq11 (⟨100000000, 0, 69314718⟩) rfl
                                                                                have qq34 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq35 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                                have qq36 := Cash.L.log2Upper _ _ qq12 (Cash.Proof.left1 _ _ _ _ _ qq34 qq35)
                                                                                have qq37 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq23 rfl
                                                                                have qq39 := Cash.Proof.mulL _ _ _ _ _ _ qq37 qq38 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq40 := Cash.L.posScaleD _ _ _ 1 qq33 qq39 (Cash.L.packD _ _ qq36)
                                                                                have qq41 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre
                                                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq40
                                                                                have qq42 := @Cash.Proof.hpos ℝ qq11 (⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩) rfl
                                                                                have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩)
                                                                                  (⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq44 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩)
                                                                                  (⟨0, 1894683325524811473540337, 19105996799999999⟩) qq23 rfl
                                                                                have qq45 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                  ⟨0, 1894683325524811473540337, 19105996799999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq46 := Cash.Proof.hmul _ _ _ _ _ qq41 qq42 (Cash.Proof.mulL _ _ _ _ _ _ qq43 qq44 qq45)
                                                                                let qq48 : ℝ := Nat.cast qq3.N
                                                                                let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 9 Cash.Proof.eps)
                                                                                let qq50 := Cash.Proof.pre (Cash.L.Lg qq49) 1 Cash.Proof.eps
                                                                                let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
                                                                                let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 8 Cash.Proof.eps)
                                                                                let qq53 := Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps
                                                                                let qq54 := Cash.Proof.pre qq48 1 Cash.Proof.eps
                                                                                let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq54
                                                                                let qq56 := Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps
                                                                                let qq57 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq56
                                                                                let qq58 := Cash.Proof.node qq51 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq57)
                                                                                have qq59 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq52
                                                                                have qq60 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq55
                                                                                have qq61 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq49
                                                                                have qq62 := Cash.Proof.preB qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq62 rfl
                                                                                let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq53
                                                                                let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
                                                                                have qq66 := @Cash.Proof.cLeaf ℝ qq11 qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq67 := @Cash.Proof.cLeaf ℝ qq11 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq68 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq53) qq57 qq64 qq65 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq66 qq67
                                                                                  (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq69 := Cash.Proof.left1 _ _ _ _ _ qq68 (@Cash.Proof.azr ℝ qq11 qq51)
                                                                                have qq70 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq59 qq60 qq61 qq63 (@Cash.Proof.aj ℝ qq11 qq64 qq65) qq69
                                                                                let qq74 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 4 Cash.Proof.eps)
                                                                                let qq76 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2 Cash.Proof.eps)
                                                                                let qq79 : ℝ := Nat.cast qq4.G
                                                                                let qq80 := Cash.Proof.pre qq79 10000 Cash.Proof.eps
                                                                                let qq81 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq80
                                                                                let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 5000 Cash.Proof.eps)
                                                                                let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 2500 Cash.Proof.eps)
                                                                                let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 1250 Cash.Proof.eps)
                                                                                let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 625 Cash.Proof.eps)
                                                                                let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 624 Cash.Proof.eps)
                                                                                let qq93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 312 Cash.Proof.eps)
                                                                                let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 156 Cash.Proof.eps)
                                                                                let qq97 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 78 Cash.Proof.eps)
                                                                                let qq99 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 39 Cash.Proof.eps)
                                                                                let qq101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 38 Cash.Proof.eps)
                                                                                let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 19 Cash.Proof.eps)
                                                                                let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 18 Cash.Proof.eps)
                                                                                let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 9 Cash.Proof.eps)
                                                                                let qq109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 8 Cash.Proof.eps)
                                                                                let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 4 Cash.Proof.eps)
                                                                                let qq113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq79 2 Cash.Proof.eps)
                                                                                let qq115 := Cash.Proof.pre qq79 1 Cash.Proof.eps
                                                                                let qq116 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq115
                                                                                have qq117 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq116
                                                                                let qq119 := Cash.Proof.pre qq8 32 Cash.Proof.eps
                                                                                let qq120 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq119
                                                                                let qq122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 16 Cash.Proof.eps)
                                                                                let qq124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 8 Cash.Proof.eps)
                                                                                let qq126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 4 Cash.Proof.eps)
                                                                                let qq128 := Cash.Proof.pre qq8 2 Cash.Proof.eps
                                                                                let qq129 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq128
                                                                                let qq131 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                                let qq132 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq131
                                                                                have qq133 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq132
                                                                                have qq134 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq135 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
                                                                                  (⟨6, 0, 0⟩) rfl
                                                                                have qq136 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq137 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                  (⟨3, 0, 0⟩) rfl
                                                                                have qq138 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq139 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                  (⟨2, 0, 0⟩) rfl
                                                                                have qq140 := Cash.L.assemble _ _ _ _ _ _ qq12 qq12 (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq138 qq139
                                                                                have qq141 := Cash.L.assemble _ _ _ _ _ _ qq140 qq12 (@Cash.Proof.hpos ℝ qq11 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq136 qq137
                                                                                have qq142 := Cash.L.assemble _ _ _ _ _ _ qq141 qq141 (@Cash.Proof.hpos ℝ qq11 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq11 (⟨8, 0, 0⟩) rfl) qq134 qq135
                                                                                have qq143 := Cash.Proof.mLeaf _ _ _ (⟨15625, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq144 := Cash.L.assemble _ _ _ _ _ _ qq13 qq142 (@Cash.Proof.hpos ℝ qq11 (⟨15625, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq11 (⟨64, 0, 0⟩) rfl) qq143
                                                                                  (@Cash.Proof.ajs ℝ _ _ _)
                                                                                have qq145 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                                have qq146 := Cash.Proof.left0 _ _ _ _ _ qq145 (@Cash.Proof.azl ℝ qq11 qq132)
                                                                                have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq148 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 0⟩) rfl)
                                                                                have qq149 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq11 (⟨1000000, 0, 0⟩) rfl) qq147 qq148
                                                                                have qq150 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                                have qq151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq11 1000000) qq150
                                                                                have qq152 := @Cash.Proof.ajs ℝ qq11 qq132 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                                have qq153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq8) qq151 qq152
                                                                                have qq154 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq153 (And.left (Dial.pay qq3))
                                                                                have qq155 := @Cash.Proof.cLeaf ℝ qq11 qq131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq156 := Cash.Proof.both _ _ _ _ _ _ _ qq145 qq155 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq157 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq11 qq131) rfl
                                                                                have qq159 := Cash.Proof.mulL _ _ _ _ _ _ qq157 qq158 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq160 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 999999⟩) rfl) qq159 (Cash.L.negD _ _ 5 qq156 (Cash.L.packD _ _ qq154))
                                                                                have qq161 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq162 := @Cash.Proof.cLeaf ℝ qq11 qq131 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                have qq163 := Cash.Proof.both _ _ _ _ _ _ _ qq161 qq162 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq131) rfl
                                                                                have qq166 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq132
                                                                                have qq167 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq11 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq164 qq165 qq166)
                                                                                  (Cash.L.negD _ _ _ qq163 qq160)
                                                                                have qq168 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                                                                have qq169 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq168 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq170 := Cash.Proof.pre (Cash.L.Lg qq132) 1 Cash.Proof.eps
                                                                                have qq171 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                                                                                have qq172 := Cash.Proof.both _ _ _ _ _ _ _ qq169 qq171 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq173 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 5⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 5⟩ qq170)
                                                                                have qq174 := Cash.L.negD _ _ _ qq172 (@Cash.L.topD ℝ qq11 qq173)
                                                                                have qq175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                have qq176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) qq23 rfl
                                                                                have qq177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) qq25 rfl
                                                                                have qq178 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq179 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq170
                                                                                have qq180 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq179
                                                                                have qq181 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq176 qq177 qq178) qq175 qq180
                                                                                have qq182 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ qq11 (⟨6, 0, 0⟩) rfl) qq181 qq174
                                                                                have qq183 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                have qq184 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq185 := Cash.Proof.both _ _ _ _ _ _ _ qq183 qq184 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq186 := Cash.Proof.left0 _ _ _ _ _ qq185 (@Cash.Proof.azl ℝ qq11 qq179)
                                                                                have qq188 := fun (qq130 : Cash.L.D qq132 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq133 qq144 qq146 qq186 _ _ _ _ qq130 qq149 qq167 qq182
                                                                                  (@Eq.refl Bool true)
                                                                                have qq189 := Cash.Proof.preB qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq189 rfl
                                                                                have qq192 := fun (qq127 : Cash.L.D qq129 6) => Cash.L.Product.conflict _ _ _ qq190 _ _ _ (Cash.L.refute _ _ qq188) (Cash.L.refute _ _ qq188) qq127
                                                                                  (@Eq.refl Bool true)
                                                                                have qq193 := Cash.Proof.preB qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq193 rfl
                                                                                have qq196 := fun (qq125 : Cash.L.D qq126 6) => Cash.L.Product.conflict _ _ _ qq194 _ _ _ (Cash.L.refute _ _ qq192) (Cash.L.refute _ _ qq192) qq125
                                                                                  (@Eq.refl Bool true)
                                                                                have qq197 := Cash.Proof.preB qq8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq197 rfl
                                                                                have qq200 := fun (qq123 : Cash.L.D qq124 6) => Cash.L.Product.conflict _ _ _ qq198 _ _ _ (Cash.L.refute _ _ qq196) (Cash.L.refute _ _ qq196) qq123
                                                                                  (@Eq.refl Bool true)
                                                                                have qq201 := Cash.Proof.preB qq8 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq201 rfl
                                                                                have qq204 := fun (qq121 : Cash.L.D qq122 6) => Cash.L.Product.conflict _ _ _ qq202 _ _ _ (Cash.L.refute _ _ qq200) (Cash.L.refute _ _ qq200) qq121
                                                                                  (@Eq.refl Bool true)
                                                                                have qq205 := Cash.Proof.preB qq8 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq205 rfl
                                                                                have qq208 := fun (qq118 : Cash.L.D qq120 6) => Cash.L.Product.conflict _ _ _ qq206 _ _ _ (Cash.L.refute _ _ qq204) (Cash.L.refute _ _ qq204) qq118
                                                                                  (@Eq.refl Bool true)
                                                                                have qq209 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq11 qq8)
                                                                                have qq210 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq209 qq190) qq194
                                                                                have qq211 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq210 qq198) qq202
                                                                                have qq212 := @Cash.Proof.cLeaf ℝ qq11 qq119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq213 := @Cash.Proof.normNeg ℝ _ (qq8 ^ 32 :) qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq119) (Cash.Proof.powDouble _ _ _ _ qq211 qq206) qq212
                                                                                have qq214 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq79) qq213 (@Cash.Proof.ajs ℝ _ qq116 _)
                                                                                have qq215 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq214 (And.left (And.right (Dial.pay qq3)))
                                                                                have qq216 := @Cash.Proof.cLeaf ℝ qq11 qq119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq217 := @Cash.Proof.cLeaf ℝ qq11 qq115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq218 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq119) qq116 qq120 (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq115) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq216 qq217 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq219 := @Cash.Proof.cLeaf ℝ qq11 qq115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq220 := @Cash.Proof.both ℝ _ qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq115) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq119) qq116 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq212 qq219 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq221 := Cash.L.negD _ _ 6 qq220 (Cash.L.negD _ _ 5 qq218 (Cash.L.packD _ _ qq215))
                                                                                have qq222 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq120
                                                                                have qq223 := Cash.Proof.left0 _ _ _ _ _ qq216 (@Cash.Proof.azl ℝ qq11 qq116)
                                                                                let qq224 := Cash.Proof.pre (Cash.L.Lg qq120) 1 Cash.Proof.eps
                                                                                have qq225 := @Cash.Proof.cLeaf ℝ qq11 qq224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq226 := Cash.Proof.pre (Cash.L.Lg qq116) 1 Cash.Proof.eps
                                                                                let qq227 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq226
                                                                                have qq228 := Cash.Proof.left1 _ _ _ _ _ qq225 (@Cash.Proof.azr ℝ qq11 qq227)
                                                                                let qq229 := Cash.Proof.node qq227 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq224)
                                                                                have qq231 := fun (qq114 : Cash.L.D qq116 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq117 qq222 qq223 qq228 _ _ 5 _ qq114 (Cash.L.refute _ _ qq208) qq221
                                                                                  (@Cash.L.topD ℝ qq11 qq229) (@Eq.refl Bool true)
                                                                                have qq232 := Cash.Proof.preB qq79 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq232 rfl
                                                                                have qq235 := fun (qq112 : Cash.L.D qq113 6) => Cash.L.Product.conflict _ _ _ qq233 _ _ _ (Cash.L.refute _ _ qq231) (Cash.L.refute _ _ qq231) qq112
                                                                                  (@Eq.refl Bool true)
                                                                                have qq236 := Cash.Proof.preB qq79 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq236 rfl
                                                                                have qq239 := fun (qq110 : Cash.L.D qq111 6) => Cash.L.Product.conflict _ _ _ qq237 _ _ _ (Cash.L.refute _ _ qq235) (Cash.L.refute _ _ qq235) qq110
                                                                                  (@Eq.refl Bool true)
                                                                                have qq240 := Cash.Proof.preB qq79 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq240 rfl
                                                                                have qq243 := fun (qq108 : Cash.L.D qq109 6) => Cash.L.Product.conflict _ _ _ qq241 _ _ _ (Cash.L.refute _ _ qq239) (Cash.L.refute _ _ qq239) qq108
                                                                                  (@Eq.refl Bool true)
                                                                                have qq244 := Cash.Proof.preB qq79 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq244 rfl
                                                                                have qq247 := fun (qq106 : Cash.L.D qq107 6) => Cash.L.Product.conflict _ _ _ qq245 _ _ _ (Cash.L.refute _ _ qq243) (Cash.L.refute _ _ qq231) qq106
                                                                                  (@Eq.refl Bool true)
                                                                                have qq248 := Cash.Proof.preB qq79 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq248 rfl
                                                                                have qq251 := fun (qq104 : Cash.L.D qq105 6) => Cash.L.Product.conflict _ _ _ qq249 _ _ _ (Cash.L.refute _ _ qq247) (Cash.L.refute _ _ qq247) qq104
                                                                                  (@Eq.refl Bool true)
                                                                                have qq252 := Cash.Proof.preB qq79 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq252 rfl
                                                                                have qq255 := fun (qq102 : Cash.L.D qq103 6) => Cash.L.Product.conflict _ _ _ qq253 _ _ _ (Cash.L.refute _ _ qq251) (Cash.L.refute _ _ qq231) qq102
                                                                                  (@Eq.refl Bool true)
                                                                                have qq256 := Cash.Proof.preB qq79 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq256 rfl
                                                                                have qq259 := fun (qq100 : Cash.L.D qq101 6) => Cash.L.Product.conflict _ _ _ qq257 _ _ _ (Cash.L.refute _ _ qq255) (Cash.L.refute _ _ qq255) qq100
                                                                                  (@Eq.refl Bool true)
                                                                                have qq260 := Cash.Proof.preB qq79 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq260 rfl
                                                                                have qq263 := fun (qq98 : Cash.L.D qq99 6) => Cash.L.Product.conflict _ _ _ qq261 _ _ _ (Cash.L.refute _ _ qq259) (Cash.L.refute _ _ qq231) qq98
                                                                                  (@Eq.refl Bool true)
                                                                                have qq264 := Cash.Proof.preB qq79 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq264 rfl
                                                                                have qq267 := fun (qq96 : Cash.L.D qq97 6) => Cash.L.Product.conflict _ _ _ qq265 _ _ _ (Cash.L.refute _ _ qq263) (Cash.L.refute _ _ qq263) qq96
                                                                                  (@Eq.refl Bool true)
                                                                                have qq268 := Cash.Proof.preB qq79 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq268 rfl
                                                                                have qq271 := fun (qq94 : Cash.L.D qq95 6) => Cash.L.Product.conflict _ _ _ qq269 _ _ _ (Cash.L.refute _ _ qq267) (Cash.L.refute _ _ qq267) qq94
                                                                                  (@Eq.refl Bool true)
                                                                                have qq272 := Cash.Proof.preB qq79 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
                                                                                have qq275 := fun (qq92 : Cash.L.D qq93 6) => Cash.L.Product.conflict _ _ _ qq273 _ _ _ (Cash.L.refute _ _ qq271) (Cash.L.refute _ _ qq271) qq92
                                                                                  (@Eq.refl Bool true)
                                                                                have qq276 := Cash.Proof.preB qq79 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq276 rfl
                                                                                have qq279 := fun (qq90 : Cash.L.D qq91 6) => Cash.L.Product.conflict _ _ _ qq277 _ _ _ (Cash.L.refute _ _ qq275) (Cash.L.refute _ _ qq275) qq90
                                                                                  (@Eq.refl Bool true)
                                                                                have qq280 := Cash.Proof.preB qq79 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq280 rfl
                                                                                have qq283 := fun (qq88 : Cash.L.D qq89 6) => Cash.L.Product.conflict _ _ _ qq281 _ _ _ (Cash.L.refute _ _ qq279) (Cash.L.refute _ _ qq231) qq88
                                                                                  (@Eq.refl Bool true)
                                                                                have qq284 := Cash.Proof.preB qq79 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq284 rfl
                                                                                have qq287 := fun (qq86 : Cash.L.D qq87 6) => Cash.L.Product.conflict _ _ _ qq285 _ _ _ (Cash.L.refute _ _ qq283) (Cash.L.refute _ _ qq283) qq86
                                                                                  (@Eq.refl Bool true)
                                                                                have qq288 := Cash.Proof.preB qq79 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq288 rfl
                                                                                have qq291 := fun (qq84 : Cash.L.D qq85 6) => Cash.L.Product.conflict _ _ _ qq289 _ _ _ (Cash.L.refute _ _ qq287) (Cash.L.refute _ _ qq287) qq84
                                                                                  (@Eq.refl Bool true)
                                                                                have qq292 := Cash.Proof.preB qq79 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq292 rfl
                                                                                have qq295 := fun (qq82 : Cash.L.D qq83 6) => Cash.L.Product.conflict _ _ _ qq293 _ _ _ (Cash.L.refute _ _ qq291) (Cash.L.refute _ _ qq291) qq82
                                                                                  (@Eq.refl Bool true)
                                                                                have qq296 := Cash.Proof.preB qq79 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq296 rfl
                                                                                have qq299 := fun (qq78 : Cash.L.D qq81 6) => Cash.L.Product.conflict _ _ _ qq297 _ _ _ (Cash.L.refute _ _ qq295) (Cash.L.refute _ _ qq295) qq78
                                                                                  (@Eq.refl Bool true)
                                                                                have qq300 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq11 qq79)
                                                                                have qq301 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq300 qq233) qq237
                                                                                have qq302 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq301 qq241) (@Cash.Proof.normAtom ℝ qq11 qq79) qq245
                                                                                have qq303 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq302 qq249) (@Cash.Proof.normAtom ℝ qq11 qq79) qq253
                                                                                have qq304 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq303 qq257) (@Cash.Proof.normAtom ℝ qq11 qq79) qq261
                                                                                have qq305 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq304 qq265) qq269
                                                                                have qq306 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq305 qq273) qq277
                                                                                have qq307 := Cash.Proof.powSucc _ _ _ _ _ qq306 (@Cash.Proof.normAtom ℝ qq11 qq79) qq281
                                                                                have qq308 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq307 qq285) qq289
                                                                                have qq309 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq308 qq293) qq297
                                                                                have qq310 := @Cash.Proof.cLeaf ℝ qq11 qq80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq311 := @Cash.Proof.normNeg ℝ _ (qq79 ^ 10000 :) qq81 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq80) qq309 qq310
                                                                                have qq312 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq48) qq311 (@Cash.Proof.ajs ℝ _ qq55 _)
                                                                                have qq313 := And.left (And.right (And.right (And.right (Dial.pay qq3))))
                                                                                have qq314 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq312 qq313
                                                                                have qq315 := @Cash.Proof.cLeaf ℝ qq11 qq80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq316 := @Cash.Proof.cLeaf ℝ qq11 qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq317 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq80) qq55 qq81 (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq54) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq315 qq316 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq318 := @Cash.Proof.cLeaf ℝ qq11 qq54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq319 := @Cash.Proof.both ℝ _ qq81 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq54) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq80) qq55 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq310 qq318 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq320 := Cash.L.negD _ _ 6 qq319 (Cash.L.negD _ _ 5 qq317 (Cash.L.packD _ _ qq314))
                                                                                have qq321 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq81
                                                                                have qq322 := Cash.Proof.left0 _ _ _ _ _ qq315 (@Cash.Proof.azl ℝ qq11 qq55)
                                                                                let qq323 := Cash.Proof.pre (Cash.L.Lg qq81) 1 Cash.Proof.eps
                                                                                have qq324 := @Cash.Proof.cLeaf ℝ qq11 qq323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq325 := Cash.Proof.left1 _ _ _ _ _ qq324 (@Cash.Proof.azr ℝ qq11 qq65)
                                                                                let qq326 := Cash.Proof.node qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq323)
                                                                                have qq328 := fun (qq77 : Cash.L.D qq55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq60 qq321 qq322 qq325 _ _ 5 _ qq77 (Cash.L.refute _ _ qq299) qq320
                                                                                  (@Cash.L.topD ℝ qq11 qq326) (@Eq.refl Bool true)
                                                                                have qq329 := Cash.Proof.preB qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq329 rfl
                                                                                have qq332 := fun (qq75 : Cash.L.D qq76 6) => Cash.L.Product.conflict _ _ _ qq330 _ _ _ (Cash.L.refute _ _ qq328) (Cash.L.refute _ _ qq328) qq75
                                                                                  (@Eq.refl Bool true)
                                                                                have qq333 := Cash.Proof.preB qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq333 rfl
                                                                                have qq336 := fun (qq73 : Cash.L.D qq74 6) => Cash.L.Product.conflict _ _ _ qq334 _ _ _ (Cash.L.refute _ _ qq332) (Cash.L.refute _ _ qq332) qq73
                                                                                  (@Eq.refl Bool true)
                                                                                have qq337 := Cash.Proof.preB qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq337 rfl
                                                                                have qq340 := fun (qq72 : Cash.L.D qq52 6) => Cash.L.Product.conflict _ _ _ qq338 _ _ _ (Cash.L.refute _ _ qq336) (Cash.L.refute _ _ qq336) qq72
                                                                                  (@Eq.refl Bool true)
                                                                                have qq342 := fun (qq71 : Cash.L.D qq49 6) => Cash.L.Product.conflict _ _ _ qq63 _ _ _ (Cash.L.refute _ _ qq340) (Cash.L.refute _ _ qq328) qq71 rfl
                                                                                have qq343 := @Cash.L.weaken ℝ _ qq49 1 3 rfl (Cash.L.refute _ _ qq342)
                                                                                have qq344 := fun (qq47 : Cash.L.D qq58 3) => Cash.L.orClash _ _ _ _ qq70 qq343 qq47
                                                                                have qq345 := @Cash.L.unpackD ℝ qq11 qq58 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq344)
                                                                                have qq346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 777424999999⟩) (⟨17857, 0, 777424999999⟩) (@Cash.Proof.epsR ℝ qq11 qq50) (@Eq.refl Bool true)
                                                                                have qq347 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 777424999999⟩) (⟨0, 17857, 777424999999⟩) (@Cash.Proof.epsR ℝ qq11 qq53) (@Eq.refl Bool true)
                                                                                have qq348 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 777424999999⟩) (⟨0, 17857, 777424999999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                let qq349 := Cash.Proof.leaf ⟨0, 17857, 777424999999⟩ qq53
                                                                                let qq350 := Cash.Proof.leaf ⟨0, 17857, 777424999999⟩ qq56
                                                                                have qq351 := Cash.Proof.mulL _ _ _ _ _ _ qq347 qq348 (@Cash.Proof.aj ℝ qq11 qq349 qq350)
                                                                                let qq352 := Cash.Proof.leaf ⟨17857, 0, 777424999999⟩ qq50
                                                                                have qq353 := @Cash.Proof.aj ℝ qq11 qq352 (Cash.Proof.node qq349 qq350)
                                                                                have qq354 := Cash.Proof.heqMul _ _ _ qq345 (Cash.Proof.mulL _ _ _ _ _ _ qq346 qq351 qq353)
                                                                                let qq355 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 1250 Cash.Proof.eps)
                                                                                have qq356 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq355
                                                                                let qq357 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2500 Cash.Proof.eps)
                                                                                have qq358 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq357
                                                                                have qq359 := Cash.Proof.preB qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq359 rfl
                                                                                let qq361 := Cash.Proof.pre (Cash.L.Lg qq355) 1 Cash.Proof.eps
                                                                                have qq362 := @Cash.Proof.aLeaf ℝ qq11 qq361 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq363 := @Cash.Proof.cLeaf ℝ qq11 qq361 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq364 := Cash.Proof.pre (Cash.L.Lg qq357) 1 Cash.Proof.eps
                                                                                let qq365 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq364
                                                                                have qq366 := Cash.Proof.left1 _ _ _ _ _ qq363 (@Cash.Proof.azr ℝ qq11 qq365)
                                                                                have qq367 := Cash.L.sqLinked _ _ _ _ _ _ qq356 qq358 qq360 qq362 qq366
                                                                                have qq368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 199020799999999⟩) (⟨17857, 0, 199020799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq364)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq369 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 199020799999999⟩) (⟨0, 17857, 99510399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq361) (@Eq.refl Bool true)
                                                                                let qq370 := Cash.Proof.leaf ⟨0, 17857, 99510399999999⟩ qq361
                                                                                have qq371 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 199020799999999⟩ qq364) qq370
                                                                                have qq372 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq367)) (Cash.Proof.mulL _ _ _ _ _ _ qq368 qq369 qq371)
                                                                                have qq373 := Cash.Proof.hadd _ _ _ _ _ qq354 qq372 (@Cash.Proof.both ℝ _ qq352 _ _ qq370 _ _ _ (@Cash.Proof.aj ℝ _ qq352 _)
                                                                                  (@Cash.Proof.left0 ℝ _ qq349 qq350 qq370 _ _ (@Cash.Proof.aj ℝ _ qq349 qq370) (@Cash.Proof.aj ℝ _ _ qq350)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq374 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq46 qq373 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq375 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq99
                                                                                have qq376 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq97
                                                                                let qq377 := Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps
                                                                                have qq378 := @Cash.Proof.aLeaf ℝ qq11 qq377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq379 := @Cash.Proof.cLeaf ℝ qq11 qq377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq380 := Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps
                                                                                let qq381 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq380
                                                                                have qq382 := Cash.Proof.left1 _ _ _ _ _ qq379 (@Cash.Proof.azr ℝ qq11 qq381)
                                                                                have qq383 := Cash.L.sqLinked _ _ _ _ _ _ qq375 qq376 qq265 qq378 qq382
                                                                                have qq384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 621939999⟩) (⟨17857, 0, 621939999⟩) (@Cash.Proof.epsR ℝ qq11 qq380) (@Eq.refl Bool true)
                                                                                have qq385 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 621939999⟩) (⟨0, 17857, 310969999⟩) (@Cash.Proof.epsR ℝ qq11 qq377) (@Eq.refl Bool true)
                                                                                let qq386 := Cash.Proof.leaf ⟨17857, 0, 621939999⟩ qq380
                                                                                have qq387 := @Cash.Proof.aj ℝ qq11 qq386 (Cash.Proof.leaf ⟨0, 17857, 310969999⟩ qq377)
                                                                                have qq388 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq383)) (Cash.Proof.mulL _ _ _ _ _ _ qq384 qq385 qq387)
                                                                                have qq389 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq374 qq388 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ qq386 _ _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ _ qq386) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq390 := @Cash.Proof.aLeaf ℝ qq11 qq364 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq391 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 5000 Cash.Proof.eps)
                                                                                have qq392 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq391
                                                                                have qq393 := Cash.Proof.preB qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq393 rfl
                                                                                have qq395 := @Cash.Proof.cLeaf ℝ qq11 qq364 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq396 := Cash.Proof.pre (Cash.L.Lg qq391) 1 Cash.Proof.eps
                                                                                let qq397 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq396
                                                                                have qq398 := Cash.Proof.left0 _ _ _ _ _ qq395 (@Cash.Proof.azl ℝ qq11 qq397)
                                                                                have qq399 := Cash.L.sqLinked _ _ _ _ _ _ qq358 qq392 qq394 qq390 qq398
                                                                                have qq400 := @Cash.Proof.cLeaf ℝ qq11 qq396 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq401 := Cash.Proof.both _ _ _ _ _ _ _ qq395 qq400 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq402 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq364) rfl
                                                                                have qq403 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                let qq404 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq396
                                                                                have qq405 := Cash.Proof.mulL _ _ _ _ _ _ qq402 qq403 (@Cash.Proof.aj ℝ qq11 qq365 qq404)
                                                                                have qq406 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq405 (Cash.L.negD _ _ 4 qq401 (Cash.L.packD _ _ qq399))
                                                                                have qq407 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq365 qq404) Cash.Proof.Kind.eq qq406
                                                                                have qq408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 199020799999999⟩) (⟨0, 17857, 199020799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq364) rfl
                                                                                have qq409 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 199020799999999⟩) (⟨17857, 0, 398041599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                let qq410 := Cash.Proof.leaf ⟨0, 17857, 199020799999999⟩ qq364
                                                                                let qq411 := Cash.Proof.leaf ⟨17857, 0, 398041599999999⟩ qq396
                                                                                have qq412 := Cash.Proof.mulL _ _ _ _ _ _ qq408 qq409 (@Cash.Proof.aj ℝ qq11 qq410 qq411)
                                                                                have qq413 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq124
                                                                                have qq414 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq122
                                                                                let qq415 := Cash.Proof.pre (Cash.L.Lg qq124) 1 Cash.Proof.eps
                                                                                have qq416 := @Cash.Proof.aLeaf ℝ qq11 qq415 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq417 := @Cash.Proof.cLeaf ℝ qq11 qq415 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq418 := Cash.Proof.pre (Cash.L.Lg qq122) 1 Cash.Proof.eps
                                                                                let qq419 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq418
                                                                                have qq420 := Cash.Proof.left1 _ _ _ _ _ qq417 (@Cash.Proof.azr ℝ qq11 qq419)
                                                                                have qq421 := Cash.L.sqLinked _ _ _ _ _ _ qq413 qq414 qq202 qq416 qq420
                                                                                have qq422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 3980415⟩) (⟨17857, 0, 3980415⟩) (@Cash.Proof.epsR ℝ qq11 qq418) (@Eq.refl Bool true)
                                                                                have qq423 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 3980415⟩) (⟨0, 17857, 1990207⟩) (@Cash.Proof.epsR ℝ qq11 qq415) (@Eq.refl Bool true)
                                                                                let qq424 := Cash.Proof.leaf ⟨17857, 0, 3980415⟩ qq418
                                                                                let qq425 := Cash.Proof.leaf ⟨0, 17857, 1990207⟩ qq415
                                                                                have qq426 := Cash.Proof.mulL _ _ _ _ _ _ qq422 qq423 (@Cash.Proof.aj ℝ qq11 qq424 qq425)
                                                                                have qq427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq421)) qq426
                                                                                let qq429 := Inv.Scale.H qq4
                                                                                let qq430 := qq429⁻¹
                                                                                let qq431 := Cash.Proof.pre qq430 64 Cash.Proof.eps
                                                                                let qq432 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq431
                                                                                let qq433 := Cash.Proof.pre (Cash.L.Lg qq432) 1 Cash.Proof.eps
                                                                                let qq434 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq433
                                                                                let qq435 := Cash.Proof.pre qq430 48 qq131
                                                                                let qq436 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq435
                                                                                let qq437 := Cash.Proof.node qq432 qq436
                                                                                let qq438 := Cash.Proof.pre (Cash.L.Lg qq437) 1 Cash.Proof.eps
                                                                                let qq439 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq438
                                                                                let qq440 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq434) qq439
                                                                                have qq441 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq437
                                                                                have qq442 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq436
                                                                                have qq443 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq432
                                                                                have qq444 := Cash.Proof.preB qq430 _ _ _ 64 64 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq445 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) qq444 rfl
                                                                                have qq446 := Cash.Proof.preB qq430 _ _ _ 64 48 (@Cash.Proof.epsL ℝ qq11 qq131)
                                                                                have qq447 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) qq446 rfl
                                                                                let qq448 := Cash.Proof.pre qq430 128 Cash.Proof.eps
                                                                                let qq449 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq448
                                                                                let qq450 := Cash.Proof.pre qq430 112 qq131
                                                                                have qq451 := @Cash.Proof.aj ℝ qq11 qq449 (Cash.Proof.leaf ⟨8, 0, 0⟩ qq450)
                                                                                have qq452 := Cash.Proof.preB qq430 _ _ _ 48 64 (@Cash.Proof.epsR ℝ qq11 qq131)
                                                                                have qq453 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) qq452 rfl
                                                                                have qq454 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preB qq430 _ _ _ 48 48 qq189) rfl
                                                                                let qq455 := Cash.Proof.pre qq430 96 qq128
                                                                                let qq456 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq455
                                                                                have qq457 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 8, 0⟩ qq450) qq456
                                                                                have qq458 := @Cash.Proof.cLeaf ℝ qq11 qq450 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                                have qq459 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.node qq449 qq456)
                                                                                have qq460 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq449 qq456) qq458 qq459
                                                                                have qq461 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq445 qq447 qq451) (Cash.Proof.mulR _ _ _ _ _ _ qq453 qq454 qq457) qq460
                                                                                let qq463 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq431
                                                                                let qq464 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq435
                                                                                have qq465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq431) rfl
                                                                                have qq466 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq435) rfl
                                                                                have qq467 := Cash.Proof.mulL _ _ _ _ _ _ qq465 qq466 (@Cash.Proof.aj ℝ qq11 qq432 qq436)
                                                                                have qq469 := Cash.Proof.preB qq430 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq470 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq469 rfl
                                                                                let qq471 := Cash.Proof.pre qq430 16 Cash.Proof.eps
                                                                                have qq472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq471) (@Eq.refl Bool true)
                                                                                let qq473 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq471
                                                                                have qq474 := Cash.Proof.mulL _ _ _ _ _ _ qq465 qq472 (@Cash.Proof.aj ℝ qq11 qq432 qq473)
                                                                                have qq475 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq432 qq473) qq436
                                                                                have qq476 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq11 qq430)
                                                                                have qq477 := Cash.Proof.preB qq430 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq477 rfl
                                                                                have qq479 := Cash.Proof.preB qq430 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq479 rfl
                                                                                have qq481 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq476 qq478) qq480
                                                                                have qq482 := Cash.Proof.preB qq430 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq482 rfl
                                                                                have qq484 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq481 qq483) qq470
                                                                                have qq485 := Cash.Proof.preB qq430 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq485 rfl
                                                                                have qq487 := Cash.Proof.preB qq430 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq487 rfl
                                                                                have qq489 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq484 qq486) qq488
                                                                                have qq490 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 qq431) rfl
                                                                                have qq491 := Cash.Proof.normMul _ qq6 _ _ _ (@Cash.Proof.normNat ℝ qq11 2) qq489 qq490
                                                                                have qq492 := Cash.Proof.preB qq430 _ _ _ 2 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq492 rfl
                                                                                have qq494 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq476 qq478) (@Cash.Proof.normAtom ℝ qq11 qq430) qq493
                                                                                have qq495 := Cash.Proof.preB qq430 _ _ _ 3 3 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq496 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq495 rfl
                                                                                have qq497 := Cash.Proof.preB qq430 _ _ _ 6 6 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq498 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq497 rfl
                                                                                have qq499 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq494 qq496) qq498
                                                                                have qq500 := Cash.Proof.preB qq430 _ _ _ 12 12 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq500 rfl
                                                                                have qq502 := Cash.Proof.preB qq430 _ _ _ 24 24 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq502 rfl
                                                                                have qq504 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq499 qq501) qq503
                                                                                have qq505 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 qq131) rfl
                                                                                have qq506 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq11 4) (@Cash.Proof.normAtom ℝ qq11 qq8) qq505
                                                                                have qq507 := Cash.Proof.preR qq430 _ _ _ 48 (@Cash.Proof.epsR ℝ qq11 qq131)
                                                                                have qq508 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) qq507 rfl
                                                                                have qq509 := Cash.Proof.normAdd _ _ _ _ _ qq491 (Cash.Proof.normMul _ qq9 _ _ _ qq506 qq504 qq508) (@Cash.Proof.aj ℝ qq11 qq432 qq436)
                                                                                have qq510 := @Cash.Proof.cLeaf ℝ qq11 qq471 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq511 := Cash.Proof.normMul qq10 qq10 _ _ _ (Cash.Proof.powDouble _ _ _ _ qq481 qq483) (Cash.Proof.powDouble _ _ _ _ qq481 qq483) qq470
                                                                                have qq512 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq432 qq473) qq475
                                                                                have qq513 := Cash.Proof.normSub _ _ _ _ _ qq509 (Cash.Proof.normNeg _ _ _ qq511 qq510) qq512
                                                                                have qq515 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq435) rfl
                                                                                have qq516 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq431) rfl
                                                                                have qq517 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq471) rfl
                                                                                let qq518 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq471
                                                                                have qq519 := Cash.Proof.mulL _ _ _ _ _ _ qq516 qq517 (@Cash.Proof.aj ℝ qq11 qq463 qq518)
                                                                                have qq520 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq463 qq518) qq464
                                                                                let qq523 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq471
                                                                                have qq524 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq523
                                                                                have qq525 := @Cash.Proof.cLeaf ℝ qq11 qq471 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq526 := @Cash.Proof.left1 ℝ _ qq432 qq473 qq523 Cash.Proof.z qq432 qq525 (@Cash.Proof.azr ℝ qq11 qq432)
                                                                                have qq527 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node qq432 qq473) qq436 qq523 qq432 qq437 qq526 (@Cash.Proof.aj ℝ qq11 qq432 qq436)
                                                                                let qq528 := Cash.Proof.pre (Cash.L.Lg qq523) 1 Cash.Proof.eps
                                                                                have qq529 := @Cash.Proof.cLeaf ℝ qq11 qq528 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq530 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq438
                                                                                have qq531 := Cash.Proof.left0 _ _ _ _ _ qq529 (@Cash.Proof.azl ℝ qq11 qq530)
                                                                                have qq532 := @Cash.Proof.cLeaf ℝ qq11 qq528 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq533 := @Cash.Proof.cLeaf ℝ qq11 qq438 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq534 := Cash.Proof.both _ _ _ _ _ _ _ qq532 qq533 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq535 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq528
                                                                                let qq536 := Cash.Proof.node qq535 qq439
                                                                                have qq537 := Cash.L.negD _ _ _ qq534 (@Cash.L.topD ℝ qq11 qq536)
                                                                                have qq541 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq465 (@Cash.L.topD ℝ qq11 qq463)
                                                                                let qq543 := Cash.Proof.pre (Cash.L.Lg qq436) 1 Cash.Proof.eps
                                                                                let qq544 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq543
                                                                                let qq545 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq544) qq439
                                                                                have qq546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨73142272, 0, 3184332799968902⟩) (⟨73142272, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq50) rfl
                                                                                have qq547 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨73142272, 0, 3184332799968902⟩) (⟨0, 73142272, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq53) rfl
                                                                                have qq548 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨73142272, 0, 3184332799968902⟩) (⟨0, 73142272, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                let qq549 := Cash.Proof.leaf ⟨0, 73142272, 3184332799968902⟩ qq53
                                                                                let qq550 := Cash.Proof.leaf ⟨0, 73142272, 3184332799968902⟩ qq56
                                                                                have qq551 := Cash.Proof.mulL _ _ _ _ _ _ qq547 qq548 (@Cash.Proof.aj ℝ qq11 qq549 qq550)
                                                                                let qq552 := Cash.Proof.leaf ⟨73142272, 0, 3184332799968902⟩ qq50
                                                                                have qq553 := @Cash.Proof.aj ℝ qq11 qq552 (Cash.Proof.node qq549 qq550)
                                                                                have qq554 := Cash.Proof.heqMul _ _ _ qq345 (Cash.Proof.mulL _ _ _ _ _ _ qq546 qq551 qq553)
                                                                                have qq555 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨285712, 0, 3184332799968902⟩) (⟨285712, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq364) rfl
                                                                                have qq556 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨285712, 0, 3184332799968902⟩) (⟨0, 571424, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq361) rfl
                                                                                let qq557 := Cash.Proof.leaf ⟨285712, 0, 3184332799968902⟩ qq364
                                                                                let qq558 := Cash.Proof.leaf ⟨0, 571424, 3184332799968902⟩ qq361
                                                                                have qq559 := Cash.Proof.mulL _ _ _ _ _ _ qq555 qq556 (@Cash.Proof.aj ℝ qq11 qq557 qq558)
                                                                                have qq560 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq367)) qq559
                                                                                let qq561 := Cash.Proof.node qq549 qq558
                                                                                have qq562 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq549 qq558) (@Cash.Proof.aj ℝ qq11 qq561 qq550)
                                                                                let qq563 := Cash.Proof.node qq552 qq557
                                                                                let qq564 := Cash.Proof.node qq561 qq550
                                                                                have qq565 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq552 qq557) qq562 (@Cash.Proof.aj ℝ qq11 qq563 qq564)
                                                                                have qq566 := @Cash.Proof.hpos ℝ qq11 (⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩) rfl
                                                                                have qq567 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩)
                                                                                  (⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq568 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩)
                                                                                  (⟨0, 315780554250770754795028, 3184332799968902⟩) qq23 rfl
                                                                                have qq569 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                  ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq570 := Cash.Proof.hmul _ _ _ _ _ qq41 qq566 (Cash.Proof.mulL _ _ _ _ _ _ qq567 qq568 qq569)
                                                                                have qq571 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩ Cash.Proof.eps) qq563
                                                                                let qq572 := Cash.Proof.node (Cash.Proof.leaf ⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩ Cash.Proof.eps) qq563
                                                                                have qq573 := @Cash.Proof.aj ℝ qq11 qq572 (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq574 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq572 (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq564
                                                                                have qq575 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq571 qq573) qq574
                                                                                have qq576 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq570 (Cash.Proof.hadd _ _ _ _ _ qq554 qq560 qq565) qq575
                                                                                have qq577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨91427840000, 0, 3184332799968902⟩) (⟨91427840000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq380) rfl
                                                                                have qq578 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨91427840000, 0, 3184332799968902⟩) (⟨0, 182855680000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq377) rfl
                                                                                let qq579 := Cash.Proof.leaf ⟨91427840000, 0, 3184332799968902⟩ qq380
                                                                                let qq580 := Cash.Proof.leaf ⟨0, 182855680000, 3184332799968902⟩ qq377
                                                                                have qq581 := Cash.Proof.mulL _ _ _ _ _ _ qq577 qq578 (@Cash.Proof.aj ℝ qq11 qq579 qq580)
                                                                                have qq582 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq383)) qq581
                                                                                have qq583 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq580
                                                                                let qq584 := Cash.Proof.node qq572 qq579
                                                                                let qq585 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq580
                                                                                have qq586 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq572 qq579) qq583 (@Cash.Proof.aj ℝ qq11 qq584 qq585)
                                                                                have qq587 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq584 qq585) qq564
                                                                                have qq588 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq576 qq582 (Cash.Proof.left0 _ _ _ _ _ qq586 qq587)
                                                                                have qq590 := @Cash.Proof.hpos ℝ qq11 (⟨17857, 0, 25474662399751223⟩) rfl
                                                                                have qq591 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq438) rfl
                                                                                have qq592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq593 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq543)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq594 := Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq543
                                                                                have qq595 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) qq594
                                                                                let qq596 := Cash.Proof.leaf ⟨0, 17857, 25474662399751223⟩ qq438
                                                                                have qq597 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) qq594) qq596
                                                                                have qq598 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq592 qq593 qq595) qq591 qq597
                                                                                have qq600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14285600000000, 0, 3184332799968902⟩) (⟨14285600000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq418) rfl
                                                                                have qq601 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨14285600000000, 0, 3184332799968902⟩) (⟨0, 28571200000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq415) rfl
                                                                                let qq602 := Cash.Proof.leaf ⟨14285600000000, 0, 3184332799968902⟩ qq418
                                                                                let qq603 := Cash.Proof.leaf ⟨0, 28571200000000, 3184332799968902⟩ qq415
                                                                                have qq604 := Cash.Proof.mulL _ _ _ _ _ _ qq600 qq601 (@Cash.Proof.aj ℝ qq11 qq602 qq603)
                                                                                have qq605 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq421)) qq604
                                                                                have qq606 := @Cash.Proof.ajs ℝ qq11 qq602 (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps)
                                                                                let qq607 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) qq602
                                                                                have qq608 := Cash.Proof.right0 _ _ _ _ _ qq606 (@Cash.Proof.aj ℝ qq11 qq607 qq594)
                                                                                let qq609 := Cash.Proof.node qq596 qq603
                                                                                have qq610 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq607 qq594) qq609
                                                                                have qq611 := Cash.Proof.both _ _ _ _ _ _ _ qq608 (@Cash.Proof.ajs ℝ qq11 qq603 qq596) qq610
                                                                                let qq613 := Cash.Proof.leaf ⟨0, 285712, 3184332799968902⟩ qq364
                                                                                have qq614 := @Cash.Proof.ajs ℝ qq11 qq613 (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps)
                                                                                let qq615 := Cash.Proof.leaf ⟨142856, 0, 3184332799968902⟩ qq396
                                                                                let qq616 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) qq613
                                                                                let qq617 := Cash.Proof.node qq615 qq602
                                                                                have qq618 := Cash.Proof.both _ _ _ _ _ _ _ qq614 (@Cash.Proof.aj ℝ qq11 qq615 qq602) (@Cash.Proof.aj ℝ qq11 qq616 qq617)
                                                                                let qq619 := Cash.Proof.node qq616 qq617
                                                                                have qq620 := Cash.Proof.right0 _ _ _ _ _ qq618 (@Cash.Proof.aj ℝ qq11 qq619 qq594)
                                                                                have qq621 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq619 qq594) qq609
                                                                                have qq622 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 285712, 3184332799968902⟩) (⟨0, 285712, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq364) rfl
                                                                                have qq623 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 285712, 3184332799968902⟩) (⟨142856, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                have qq624 := @Cash.Proof.mulL ℝ _ qq365 qq404 (Cash.Proof.leaf ⟨0, 285712, 3184332799968902⟩ Cash.Proof.eps) qq613 qq615
                                                                                  (Cash.Proof.node qq613 qq615) qq622 qq623 (@Cash.Proof.aj ℝ qq11 qq613 qq615)
                                                                                let qq627 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq377
                                                                                let qq628 := Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps
                                                                                let qq629 := Cash.Proof.node (Cash.Proof.node qq627 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq628)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq226)
                                                                                have qq630 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq101
                                                                                let qq631 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq628
                                                                                have qq632 := @Cash.Proof.cLeaf ℝ qq11 qq226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq633 := @Cash.Proof.cLeaf ℝ qq11 qq628 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq634 := @Cash.Proof.left1 ℝ _ qq627 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq628) qq631 Cash.Proof.z qq627 qq633 (@Cash.Proof.azr ℝ qq11 qq627)
                                                                                have qq635 := Cash.Proof.both _ _ _ _ _ _ _ qq634 qq632 (@Cash.Proof.azr ℝ qq11 qq627)
                                                                                have qq636 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq630 qq117 qq375 qq261 (@Cash.Proof.aj ℝ qq11 qq631 qq227) qq635
                                                                                have qq637 := @Cash.L.weaken ℝ _ qq99 1 3 rfl (Cash.L.refute _ _ qq263)
                                                                                have qq638 := fun (qq626 : Cash.L.D qq629 3) => Cash.L.orClash _ _ _ _ qq636 qq637 qq626
                                                                                have qq639 := @Cash.L.unpackD ℝ qq11 qq629 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq638)
                                                                                have qq640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨182855680000, 0, 3184332799968902⟩) (⟨0, 182855680000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq641 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨182855680000, 0, 3184332799968902⟩) (⟨182855680000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq377) rfl
                                                                                have qq642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨182855680000, 0, 3184332799968902⟩) (⟨0, 182855680000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq628)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq643 := Cash.Proof.leaf ⟨182855680000, 0, 3184332799968902⟩ qq377
                                                                                let qq644 := Cash.Proof.leaf ⟨0, 182855680000, 3184332799968902⟩ qq628
                                                                                have qq645 := Cash.Proof.mulL _ _ _ _ _ _ qq641 qq642 (@Cash.Proof.aj ℝ qq11 qq643 qq644)
                                                                                let qq646 := Cash.Proof.leaf ⟨0, 182855680000, 3184332799968902⟩ qq226
                                                                                have qq647 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq643 qq644) qq646
                                                                                have qq648 := Cash.Proof.heqMul _ _ _ qq639 (Cash.Proof.mulL _ _ _ _ _ _ qq645 qq640 qq647)
                                                                                have qq649 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq93
                                                                                have qq650 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq91
                                                                                let qq651 := Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps
                                                                                have qq652 := @Cash.Proof.aLeaf ℝ qq11 qq651 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq653 := @Cash.Proof.cLeaf ℝ qq11 qq651 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq654 := Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps
                                                                                let qq655 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq654
                                                                                have qq656 := Cash.Proof.left1 _ _ _ _ _ qq653 (@Cash.Proof.azr ℝ qq11 qq655)
                                                                                have qq657 := Cash.L.sqLinked _ _ _ _ _ _ qq649 qq650 qq277 qq652 qq656
                                                                                have qq658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11428480000, 0, 3184332799968902⟩) (⟨11428480000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq654)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq659 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨11428480000, 0, 3184332799968902⟩) (⟨0, 22856960000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq651)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq660 := Cash.Proof.leaf ⟨11428480000, 0, 3184332799968902⟩ qq654
                                                                                let qq661 := Cash.Proof.leaf ⟨0, 22856960000, 3184332799968902⟩ qq651
                                                                                have qq662 := Cash.Proof.mulL _ _ _ _ _ _ qq658 qq659 (@Cash.Proof.aj ℝ qq11 qq660 qq661)
                                                                                have qq663 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq657)) qq662
                                                                                let qq664 := Cash.Proof.node qq643 qq660
                                                                                have qq665 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq643 qq660) (@Cash.Proof.aj ℝ qq11 qq664 qq644)
                                                                                let qq666 := Cash.Proof.node qq664 qq644
                                                                                have qq667 := Cash.Proof.right0 _ _ _ _ _ qq665 (@Cash.Proof.aj ℝ qq11 qq666 qq661)
                                                                                have qq668 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq666 qq661) qq646
                                                                                have qq669 := Cash.Proof.hadd _ _ _ _ _ qq648 qq663 (Cash.Proof.left0 _ _ _ _ _ qq667 qq668)
                                                                                let qq670 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 19 Cash.Proof.eps)
                                                                                have qq671 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq670
                                                                                let qq672 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 38 Cash.Proof.eps)
                                                                                have qq673 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq672
                                                                                have qq674 := Cash.Proof.preB qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq675 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq674 rfl
                                                                                let qq676 := Cash.Proof.pre (Cash.L.Lg qq670) 1 Cash.Proof.eps
                                                                                have qq677 := @Cash.Proof.aLeaf ℝ qq11 qq676 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq678 := @Cash.Proof.cLeaf ℝ qq11 qq676 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq679 := Cash.Proof.pre (Cash.L.Lg qq672) 1 Cash.Proof.eps
                                                                                let qq680 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq679
                                                                                have qq681 := Cash.Proof.left1 _ _ _ _ _ qq678 (@Cash.Proof.azr ℝ qq11 qq680)
                                                                                have qq682 := Cash.L.sqLinked _ _ _ _ _ _ qq671 qq673 qq675 qq677 qq681
                                                                                have qq683 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨18285568, 0, 3184332799968902⟩) (⟨18285568, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq679)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq684 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨18285568, 0, 3184332799968902⟩) (⟨0, 36571136, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq676)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq685 := Cash.Proof.leaf ⟨18285568, 0, 3184332799968902⟩ qq679
                                                                                let qq686 := Cash.Proof.leaf ⟨0, 36571136, 3184332799968902⟩ qq676
                                                                                have qq687 := Cash.Proof.mulL _ _ _ _ _ _ qq683 qq684 (@Cash.Proof.aj ℝ qq11 qq685 qq686)
                                                                                have qq688 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq682)) qq687
                                                                                let qq689 := Cash.Proof.node qq664 qq685
                                                                                have qq690 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq664 qq685) (@Cash.Proof.aj ℝ qq11 qq689 qq644)
                                                                                let qq691 := Cash.Proof.node qq689 qq644
                                                                                have qq692 := Cash.Proof.left0 _ _ _ _ _ qq690 (@Cash.Proof.aj ℝ qq11 qq691 qq661)
                                                                                let qq693 := Cash.Proof.node qq691 qq661
                                                                                have qq694 := Cash.Proof.right0 _ _ _ _ _ qq692 (@Cash.Proof.aj ℝ qq11 qq693 qq686)
                                                                                have qq695 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq693 qq686) qq646
                                                                                have qq696 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq669 qq688 (Cash.Proof.left0 _ _ _ _ _ qq694 qq695)
                                                                                let qq697 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 6 Cash.Proof.eps)
                                                                                have qq698 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq697
                                                                                let qq699 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 12 Cash.Proof.eps)
                                                                                have qq700 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq699
                                                                                let qq701 := Cash.Proof.pre (Cash.L.Lg qq697) 1 Cash.Proof.eps
                                                                                have qq702 := @Cash.Proof.aLeaf ℝ qq11 qq701 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq703 := @Cash.Proof.cLeaf ℝ qq11 qq701 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq704 := Cash.Proof.pre (Cash.L.Lg qq699) 1 Cash.Proof.eps
                                                                                let qq705 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq704
                                                                                have qq706 := Cash.Proof.left1 _ _ _ _ _ qq703 (@Cash.Proof.azr ℝ qq11 qq705)
                                                                                have qq707 := Cash.L.sqLinked _ _ _ _ _ _ qq698 qq700 qq498 qq702 qq706
                                                                                have qq708 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 6368665599937805⟩) (⟨0, 17857, 6368665599937805⟩) (@Cash.Proof.epsR ℝ qq11 qq704)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq709 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 6368665599937805⟩) (⟨17857, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq701)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq710 := Cash.Proof.leaf ⟨0, 17857, 6368665599937805⟩ qq704
                                                                                let qq711 := Cash.Proof.leaf ⟨17857, 0, 3184332799968902⟩ qq701
                                                                                have qq712 := Cash.Proof.mulL _ _ _ _ _ _ qq708 qq709 (@Cash.Proof.aj ℝ qq11 qq710 qq711)
                                                                                have qq713 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq707)) qq712
                                                                                let qq714 := Cash.Proof.node qq689 qq710
                                                                                have qq715 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq689 qq710) (@Cash.Proof.aj ℝ qq11 qq714 qq644)
                                                                                let qq716 := Cash.Proof.node qq714 qq644
                                                                                have qq717 := Cash.Proof.left0 _ _ _ _ _ qq715 (@Cash.Proof.aj ℝ qq11 qq716 qq661)
                                                                                let qq718 := Cash.Proof.node qq716 qq661
                                                                                let qq719 := Cash.Proof.node qq686 qq711
                                                                                have qq720 := Cash.Proof.both _ _ _ _ _ _ _ qq717 (@Cash.Proof.aj ℝ qq11 qq686 qq711) (@Cash.Proof.aj ℝ qq11 qq718 qq719)
                                                                                have qq721 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq718 qq719) qq646
                                                                                have qq722 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq696 qq713 (Cash.Proof.left0 _ _ _ _ _ qq720 qq721)
                                                                                have qq723 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq103
                                                                                let qq724 := Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps
                                                                                have qq725 := @Cash.Proof.aLeaf ℝ qq11 qq724 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq726 := @Cash.Proof.cLeaf ℝ qq11 qq724 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq727 := @Cash.Proof.left1 ℝ _ qq631 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq724) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq724) Cash.Proof.z qq631 qq726
                                                                                  (@Cash.Proof.azr ℝ qq11 qq631)
                                                                                have qq728 := Cash.L.sqLinked _ _ _ _ _ _ qq723 qq630 qq257 qq725 qq727
                                                                                have qq729 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨182855680000, 0, 3184332799968902⟩) (⟨182855680000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq628) rfl
                                                                                have qq730 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨182855680000, 0, 3184332799968902⟩) (⟨0, 365711360000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq724)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq731 := Cash.Proof.leaf ⟨0, 365711360000, 3184332799968902⟩ qq724
                                                                                have qq732 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨182855680000, 0, 3184332799968902⟩ qq628) qq731
                                                                                have qq733 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq728)) (Cash.Proof.mulL _ _ _ _ _ _ qq729 qq730 qq732)
                                                                                let qq734 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 78 Cash.Proof.eps)
                                                                                have qq735 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq734
                                                                                let qq736 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 156 Cash.Proof.eps)
                                                                                have qq737 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq736
                                                                                have qq738 := Cash.Proof.preB qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq739 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq738 rfl
                                                                                let qq740 := Cash.Proof.pre (Cash.L.Lg qq734) 1 Cash.Proof.eps
                                                                                have qq741 := @Cash.Proof.aLeaf ℝ qq11 qq740 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq742 := @Cash.Proof.cLeaf ℝ qq11 qq740 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq743 := Cash.Proof.pre (Cash.L.Lg qq736) 1 Cash.Proof.eps
                                                                                let qq744 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq743
                                                                                have qq745 := Cash.Proof.left1 _ _ _ _ _ qq742 (@Cash.Proof.azr ℝ qq11 qq744)
                                                                                have qq746 := Cash.L.sqLinked _ _ _ _ _ _ qq735 qq737 qq739 qq741 qq745
                                                                                have qq747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4571392, 0, 3184332799968902⟩) (⟨4571392, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq743)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq748 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4571392, 0, 3184332799968902⟩) (⟨0, 9142784, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq740)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq749 := Cash.Proof.leaf ⟨4571392, 0, 3184332799968902⟩ qq743
                                                                                let qq750 := Cash.Proof.leaf ⟨0, 9142784, 3184332799968902⟩ qq740
                                                                                have qq751 := Cash.Proof.mulL _ _ _ _ _ _ qq747 qq748 (@Cash.Proof.aj ℝ qq11 qq749 qq750)
                                                                                have qq752 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq746)) qq751
                                                                                have qq753 := Cash.Proof.hadd _ _ _ _ _ qq733 qq752 (@Cash.Proof.both ℝ _ _ qq731 qq749 qq750 _ _ _ (@Cash.Proof.aj ℝ _ _ qq749)
                                                                                  (@Cash.Proof.ajs ℝ _ qq731 qq750) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq754 := @Cash.Proof.cLeaf ℝ qq11 qq628 (⟨0, 182855680000, 3184332799968902⟩) (⟨182855680000, 0, 3184332799968902⟩) rfl
                                                                                have qq755 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨182855680000, 0, 3184332799968902⟩ qq628) qq749 qq644 Cash.Proof.z qq749 qq754
                                                                                  (@Cash.Proof.azl ℝ qq11 qq749)
                                                                                have qq756 := Cash.Proof.left1 _ _ _ _ _ qq755 (@Cash.Proof.aj ℝ qq11 qq714 qq749)
                                                                                let qq757 := Cash.Proof.node qq714 qq749
                                                                                have qq758 := Cash.Proof.left0 _ _ _ _ _ qq756 (@Cash.Proof.aj ℝ qq11 qq757 qq661)
                                                                                let qq759 := Cash.Proof.node qq750 qq686
                                                                                let qq760 := Cash.Proof.node qq711 qq731
                                                                                have qq761 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq686 qq750) (@Cash.Proof.aj ℝ qq11 qq711 qq731) (@Cash.Proof.aj ℝ qq11 qq759 qq760)
                                                                                let qq762 := Cash.Proof.node qq757 qq661
                                                                                let qq763 := Cash.Proof.node qq759 qq760
                                                                                have qq764 := Cash.Proof.both _ _ _ _ _ _ _ qq758 qq761 (@Cash.Proof.aj ℝ qq11 qq762 qq763)
                                                                                have qq765 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq762 qq763) qq646
                                                                                have qq766 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq722 qq753 (Cash.Proof.left0 _ _ _ _ _ qq764 qq765)
                                                                                let qq767 := Cash.Proof.node qq617 qq757
                                                                                have qq768 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq617 qq757) (@Cash.Proof.aj ℝ qq11 qq767 qq661)
                                                                                let qq769 := Cash.Proof.node qq767 qq661
                                                                                have qq770 := Cash.Proof.left1 _ _ _ _ _ qq768 (@Cash.Proof.aj ℝ qq11 qq616 qq769)
                                                                                let qq771 := Cash.Proof.node qq750 qq594
                                                                                have qq772 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq594 qq750) (@Cash.Proof.aj ℝ qq11 qq771 qq686)
                                                                                let qq773 := Cash.Proof.node qq771 qq686
                                                                                have qq774 := Cash.Proof.right0 _ _ _ _ _ qq772 (@Cash.Proof.aj ℝ qq11 qq773 qq760)
                                                                                let qq775 := Cash.Proof.node qq616 qq769
                                                                                let qq776 := Cash.Proof.node qq773 qq760
                                                                                have qq777 := Cash.Proof.both _ _ _ _ _ _ _ qq770 qq774 (@Cash.Proof.aj ℝ qq11 qq775 qq776)
                                                                                let qq778 := Cash.Proof.node qq646 qq603
                                                                                have qq779 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq603 qq646) (@Cash.Proof.aj ℝ qq11 qq596 qq778)
                                                                                have qq780 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq775 qq776) (Cash.Proof.node qq596 qq778)
                                                                                have qq782 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq113
                                                                                have qq783 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq111
                                                                                let qq784 := Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps
                                                                                have qq785 := @Cash.Proof.aLeaf ℝ qq11 qq784 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq786 := @Cash.Proof.cLeaf ℝ qq11 qq784 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq787 := Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps
                                                                                let qq788 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq787
                                                                                have qq789 := Cash.Proof.left1 _ _ _ _ _ qq786 (@Cash.Proof.azr ℝ qq11 qq788)
                                                                                have qq790 := Cash.L.sqLinked _ _ _ _ _ _ qq782 qq783 qq237 qq785 qq789
                                                                                have qq791 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1462845440000, 0, 3184332799968902⟩) (⟨1462845440000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq787)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq792 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1462845440000, 0, 3184332799968902⟩) (⟨0, 2925690880000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq784)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq793 := Cash.Proof.leaf ⟨1462845440000, 0, 3184332799968902⟩ qq787
                                                                                let qq794 := Cash.Proof.leaf ⟨0, 2925690880000, 3184332799968902⟩ qq784
                                                                                have qq795 := Cash.Proof.mulL _ _ _ _ _ _ qq791 qq792 (@Cash.Proof.aj ℝ qq11 qq793 qq794)
                                                                                have qq796 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq790)) qq795
                                                                                have qq797 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq95
                                                                                let qq798 := Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps
                                                                                have qq799 := @Cash.Proof.aLeaf ℝ qq11 qq798 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq800 := @Cash.Proof.cLeaf ℝ qq11 qq798 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq801 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq651)
                                                                                have qq802 := Cash.L.sqLinked _ _ _ _ _ _ qq797 qq649 qq273 qq799 (Cash.Proof.left1 _ _ _ _ _ qq800 qq801)
                                                                                have qq803 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨22856960000, 0, 3184332799968902⟩) (⟨22856960000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq651) rfl
                                                                                have qq804 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨22856960000, 0, 3184332799968902⟩) (⟨0, 45713920000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq798)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq805 := Cash.Proof.leaf ⟨0, 45713920000, 3184332799968902⟩ qq798
                                                                                have qq806 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨22856960000, 0, 3184332799968902⟩ qq651) qq805
                                                                                have qq807 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq802)) (Cash.Proof.mulL _ _ _ _ _ _ qq803 qq804 qq806)
                                                                                have qq808 := Cash.Proof.hadd _ _ _ _ _ qq796 qq807 (@Cash.Proof.both ℝ _ qq793 qq794 _ qq805 _ _ _ (@Cash.Proof.aj ℝ _ qq793 _)
                                                                                  (@Cash.Proof.ajs ℝ _ qq794 qq805) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq809 := @Cash.Proof.cLeaf ℝ qq11 qq651 (⟨0, 22856960000, 3184332799968902⟩) (⟨22856960000, 0, 3184332799968902⟩) rfl
                                                                                have qq810 := @Cash.Proof.right1 ℝ _ qq793 (Cash.Proof.leaf ⟨22856960000, 0, 3184332799968902⟩ qq651) qq661 Cash.Proof.z qq793 qq809
                                                                                  (@Cash.Proof.azr ℝ qq11 qq793)
                                                                                have qq811 := Cash.Proof.left1 _ _ _ _ _ qq810 (@Cash.Proof.aj ℝ qq11 qq767 qq793)
                                                                                let qq812 := Cash.Proof.node qq767 qq793
                                                                                have qq813 := Cash.Proof.left1 _ _ _ _ _ qq811 (@Cash.Proof.aj ℝ qq11 qq616 qq812)
                                                                                have qq814 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq616 qq812) qq776
                                                                                let qq815 := Cash.Proof.node qq805 qq603
                                                                                have qq816 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq603 qq805) (@Cash.Proof.aj ℝ qq11 qq646 qq815)
                                                                                let qq817 := Cash.Proof.node qq646 qq815
                                                                                have qq818 := Cash.Proof.left1 _ _ _ _ _ qq816 (@Cash.Proof.aj ℝ qq11 qq596 qq817)
                                                                                have qq819 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq596 qq817) qq794
                                                                                have qq820 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq813 qq814) (Cash.Proof.right0 _ _ _ _ _ qq818 qq819) (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq822 := @Cash.Proof.cLeaf ℝ qq11 qq364 (⟨285712, 0, 3184332799968902⟩) (⟨0, 285712, 3184332799968902⟩) rfl
                                                                                have qq823 := @Cash.Proof.left1 ℝ _ qq552 qq557 qq613 Cash.Proof.z qq552 qq822 (@Cash.Proof.azr ℝ qq11 qq552)
                                                                                have qq824 := @Cash.Proof.aLeaf ℝ qq11 Cash.Proof.eps (⟨5472060095889107600508817104283, 0, 79608319999222574999999⟩) (⟨17857, 0, 25474662399751223⟩)
                                                                                  (⟨165820002905730533350443037251, 0, 2412373333309774999999⟩) rfl
                                                                                have qq825 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨165820002905730533350443037251, 0, 2412373333309774999999⟩ Cash.Proof.eps) qq552
                                                                                let qq826 := Cash.Proof.node (Cash.Proof.leaf ⟨165820002905730533350443037251, 0, 2412373333309774999999⟩ Cash.Proof.eps) qq552
                                                                                have qq827 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq824 qq823 qq825) (@Cash.Proof.aj ℝ qq11 qq826 qq579)
                                                                                have qq828 := @Cash.Proof.cLeaf ℝ qq11 qq377 (⟨0, 182855680000, 3184332799968902⟩) (⟨182855680000, 0, 3184332799968902⟩) rfl
                                                                                have qq829 := @Cash.Proof.right0 ℝ _ qq643 qq660 qq580 Cash.Proof.z qq660 qq828 (@Cash.Proof.azl ℝ qq11 qq660)
                                                                                let qq830 := Cash.Proof.node qq660 qq685
                                                                                have qq831 := @Cash.Proof.right0 ℝ _ qq664 qq685 qq580 qq660 qq830 qq829 (@Cash.Proof.aj ℝ qq11 qq660 qq685)
                                                                                have qq832 := Cash.Proof.right0 _ _ _ _ _ qq831 (@Cash.Proof.aj ℝ qq11 qq830 qq710)
                                                                                let qq833 := Cash.Proof.node qq830 qq710
                                                                                have qq834 := Cash.Proof.right0 _ _ _ _ _ qq832 (@Cash.Proof.aj ℝ qq11 qq833 qq749)
                                                                                have qq835 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq602
                                                                                let qq836 := Cash.Proof.node qq602 (Cash.Proof.leaf ⟨0, 315780554250770754795028, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq837 := Cash.Proof.right1 _ _ _ _ _ qq835 (@Cash.Proof.aj ℝ qq11 qq615 qq836)
                                                                                let qq838 := Cash.Proof.node qq615 qq836
                                                                                let qq839 := Cash.Proof.node qq833 qq749
                                                                                have qq840 := Cash.Proof.both _ _ _ _ _ _ _ qq837 qq834 (@Cash.Proof.aj ℝ qq11 qq838 qq839)
                                                                                let qq841 := Cash.Proof.node qq838 qq839
                                                                                have qq842 := Cash.Proof.right0 _ _ _ _ _ qq840 (@Cash.Proof.aj ℝ qq11 qq841 qq793)
                                                                                have qq843 := Cash.Proof.both _ _ _ _ _ _ _ qq827 qq842 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq844 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.node qq826 qq579) (Cash.Proof.node qq841 qq793)) qq776
                                                                                let qq845 := Cash.Proof.node qq558 qq805
                                                                                have qq846 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq558 qq805) (@Cash.Proof.aj ℝ qq11 qq845 qq603)
                                                                                let qq847 := Cash.Proof.node qq549 qq646
                                                                                let qq848 := Cash.Proof.node qq845 qq603
                                                                                have qq849 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq549 qq646) qq846 (@Cash.Proof.aj ℝ qq11 qq847 qq848)
                                                                                let qq850 := Cash.Proof.node qq847 qq848
                                                                                have qq851 := Cash.Proof.right1 _ _ _ _ _ qq849 (@Cash.Proof.aj ℝ qq11 qq596 qq850)
                                                                                have qq852 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq596 qq850) (Cash.Proof.node qq550 qq794)
                                                                                have qq853 := Cash.Proof.both _ _ _ _ _ _ _ qq851 (@Cash.Proof.aj ℝ qq11 qq550 qq794) qq852
                                                                                have qq854 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq843 qq844) qq853 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq856 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 39 Cash.Proof.eps)
                                                                                have qq857 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq856
                                                                                have qq858 := Cash.Proof.preB qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq859 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq858 rfl
                                                                                let qq860 := Cash.Proof.pre (Cash.L.Lg qq856) 1 Cash.Proof.eps
                                                                                have qq861 := @Cash.Proof.aLeaf ℝ qq11 qq860 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq862 := @Cash.Proof.cLeaf ℝ qq11 qq860 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq863 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq740)
                                                                                have qq864 := Cash.L.sqLinked _ _ _ _ _ _ qq857 qq735 qq859 qq861 (Cash.Proof.left1 _ _ _ _ _ qq862 qq863)
                                                                                have qq865 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9142784, 0, 3184332799968902⟩) (⟨9142784, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq740) rfl
                                                                                have qq866 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9142784, 0, 3184332799968902⟩) (⟨0, 18285568, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq860)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq867 := Cash.Proof.leaf ⟨9142784, 0, 3184332799968902⟩ qq740
                                                                                let qq868 := Cash.Proof.leaf ⟨0, 18285568, 3184332799968902⟩ qq860
                                                                                have qq869 := Cash.Proof.mulL _ _ _ _ _ _ qq865 qq866 (@Cash.Proof.aj ℝ qq11 qq867 qq868)
                                                                                have qq870 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq864)) qq869
                                                                                let qq872 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq131
                                                                                let qq873 := Cash.Proof.pre (Cash.L.Lg qq872) 1 Cash.Proof.eps
                                                                                let qq874 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 48 Cash.Proof.eps)
                                                                                let qq875 := Cash.Proof.pre (Cash.L.Lg qq874) 1 Cash.Proof.eps
                                                                                let qq876 := Cash.Proof.node qq544 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq873) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq875))
                                                                                have qq877 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq872
                                                                                have qq878 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq874
                                                                                let qq879 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq873
                                                                                let qq880 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq875
                                                                                have qq881 := @Cash.Proof.cLeaf ℝ qq11 qq873 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq882 := @Cash.Proof.cLeaf ℝ qq11 qq875 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq883 := Cash.Proof.both _ _ _ _ _ _ _ qq881 qq882 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq884 := Cash.Proof.left1 _ _ _ _ _ qq883 (@Cash.Proof.azr ℝ qq11 qq544)
                                                                                have qq885 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq877 qq878 qq442 qq508 (@Cash.Proof.aj ℝ qq11 qq879 qq880) qq884
                                                                                have qq886 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq435) rfl
                                                                                let qq888 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq435
                                                                                let qq891 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 24 Cash.Proof.eps)
                                                                                let qq895 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 3 Cash.Proof.eps)
                                                                                let qq897 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 2 Cash.Proof.eps)
                                                                                have qq899 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq11 qq429))
                                                                                let qq905 := Cash.Proof.pre qq429 1 Cash.Proof.eps
                                                                                have qq906 := @Cash.Proof.cLeaf ℝ qq11 qq905 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq907 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq429) qq906
                                                                                have qq908 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq905)
                                                                                have qq909 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq11) qq907 qq908
                                                                                let qq913 : ℝ := Cash.Proof.pre (Nat.cast qq3.n) 1 Cash.Proof.eps
                                                                                let qq914 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq913
                                                                                have qq915 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq914
                                                                                let qq917 := Cash.Proof.pre qq48 10000 Cash.Proof.eps
                                                                                let qq918 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq917
                                                                                let qq923 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 625 Cash.Proof.eps)
                                                                                let qq925 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 624 Cash.Proof.eps)
                                                                                let qq927 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 312 Cash.Proof.eps)
                                                                                let qq934 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 18 Cash.Proof.eps)
                                                                                have qq935 := Cash.Proof.preB qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq936 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq935 rfl
                                                                                have qq938 := fun (qq933 : Cash.L.D qq934 6) => Cash.L.Product.conflict _ _ _ qq936 _ _ _ (Cash.L.refute _ _ qq342) (Cash.L.refute _ _ qq342) qq933
                                                                                  (@Eq.refl Bool true)
                                                                                have qq939 := Cash.Proof.preB qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq940 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq939 rfl
                                                                                have qq942 := fun (qq932 : Cash.L.D qq670 6) => Cash.L.Product.conflict _ _ _ qq940 _ _ _ (Cash.L.refute _ _ qq938) (Cash.L.refute _ _ qq328) qq932
                                                                                  (@Eq.refl Bool true)
                                                                                have qq944 := fun (qq931 : Cash.L.D qq672 6) => Cash.L.Product.conflict _ _ _ qq675 _ _ _ (Cash.L.refute _ _ qq942) (Cash.L.refute _ _ qq942) qq931 rfl
                                                                                have qq945 := Cash.Proof.preB qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq946 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq945 rfl
                                                                                have qq948 := fun (qq930 : Cash.L.D qq856 6) => Cash.L.Product.conflict _ _ _ qq946 _ _ _ (Cash.L.refute _ _ qq944) (Cash.L.refute _ _ qq328) qq930
                                                                                  (@Eq.refl Bool true)
                                                                                have qq950 := fun (qq929 : Cash.L.D qq734 6) => Cash.L.Product.conflict _ _ _ qq859 _ _ _ (Cash.L.refute _ _ qq948) (Cash.L.refute _ _ qq948) qq929 rfl
                                                                                have qq952 := fun (qq928 : Cash.L.D qq736 6) => Cash.L.Product.conflict _ _ _ qq739 _ _ _ (Cash.L.refute _ _ qq950) (Cash.L.refute _ _ qq950) qq928 rfl
                                                                                have qq953 := Cash.Proof.preB qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq954 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq953 rfl
                                                                                have qq956 := fun (qq926 : Cash.L.D qq927 6) => Cash.L.Product.conflict _ _ _ qq954 _ _ _ (Cash.L.refute _ _ qq952) (Cash.L.refute _ _ qq952) qq926
                                                                                  (@Eq.refl Bool true)
                                                                                have qq957 := Cash.Proof.preB qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq958 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq957 rfl
                                                                                have qq960 := fun (qq924 : Cash.L.D qq925 6) => Cash.L.Product.conflict _ _ _ qq958 _ _ _ (Cash.L.refute _ _ qq956) (Cash.L.refute _ _ qq956) qq924
                                                                                  (@Eq.refl Bool true)
                                                                                have qq961 := Cash.Proof.preB qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq962 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq961 rfl
                                                                                have qq964 := fun (qq922 : Cash.L.D qq923 6) => Cash.L.Product.conflict _ _ _ qq962 _ _ _ (Cash.L.refute _ _ qq960) (Cash.L.refute _ _ qq328) qq922
                                                                                  (@Eq.refl Bool true)
                                                                                have qq965 := Cash.Proof.preB qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq966 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq965 rfl
                                                                                have qq968 := fun (qq921 : Cash.L.D qq355 6) => Cash.L.Product.conflict _ _ _ qq966 _ _ _ (Cash.L.refute _ _ qq964) (Cash.L.refute _ _ qq964) qq921
                                                                                  (@Eq.refl Bool true)
                                                                                have qq970 := fun (qq920 : Cash.L.D qq357 6) => Cash.L.Product.conflict _ _ _ qq360 _ _ _ (Cash.L.refute _ _ qq968) (Cash.L.refute _ _ qq968) qq920 rfl
                                                                                have qq972 := fun (qq919 : Cash.L.D qq391 6) => Cash.L.Product.conflict _ _ _ qq394 _ _ _ (Cash.L.refute _ _ qq970) (Cash.L.refute _ _ qq970) qq919 rfl
                                                                                have qq973 := Cash.Proof.preB qq48 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps)
                                                                                have qq974 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq973 rfl
                                                                                have qq976 := fun (qq916 : Cash.L.D qq918 6) => Cash.L.Product.conflict _ _ _ qq974 _ _ _ (Cash.L.refute _ _ qq972) (Cash.L.refute _ _ qq972) qq916
                                                                                  (@Eq.refl Bool true)
                                                                                have qq977 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq11 qq48)
                                                                                have qq978 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq977 qq330) qq334
                                                                                have qq979 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq978 qq338) (@Cash.Proof.normAtom ℝ qq11 qq48) qq63
                                                                                have qq980 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq979 qq936) (@Cash.Proof.normAtom ℝ qq11 qq48) qq940
                                                                                have qq981 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq980 qq675) (@Cash.Proof.normAtom ℝ qq11 qq48) qq946
                                                                                have qq982 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq981 qq859) qq739
                                                                                have qq983 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq982 qq954) qq958
                                                                                have qq984 := Cash.Proof.powSucc _ _ _ _ _ qq983 (@Cash.Proof.normAtom ℝ qq11 qq48) qq962
                                                                                have qq985 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq984 qq966) qq360
                                                                                have qq986 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq985 qq394) qq974
                                                                                have qq987 := @Cash.Proof.cLeaf ℝ qq11 qq917 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq988 := @Cash.Proof.normNeg ℝ _ (qq48 ^ 10000 :) qq918 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq917) qq986 qq987
                                                                                have qq989 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 (Nat.cast qq3.n)) qq988 (@Cash.Proof.ajs ℝ _ qq914 _)
                                                                                have qq990 := And.right (And.right (And.right (And.right (Dial.pay qq3))))
                                                                                have qq991 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq989 (And.left qq990)
                                                                                have qq992 := @Cash.Proof.cLeaf ℝ qq11 qq917 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq993 := @Cash.Proof.cLeaf ℝ qq11 qq913 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq994 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq917) qq914 qq918 (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq913) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq992 qq993 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq995 := @Cash.Proof.cLeaf ℝ qq11 qq913 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq996 := @Cash.Proof.both ℝ _ qq918 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq913) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq917) qq914 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq987 qq995 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq997 := Cash.L.negD _ _ 6 qq996 (Cash.L.negD _ _ 5 qq994 (Cash.L.packD _ _ qq991))
                                                                                have qq998 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq918
                                                                                have qq999 := Cash.Proof.left0 _ _ _ _ _ qq992 (@Cash.Proof.azl ℝ qq11 qq914)
                                                                                let qq1000 := Cash.Proof.pre (Cash.L.Lg qq918) 1 Cash.Proof.eps
                                                                                have qq1001 := @Cash.Proof.cLeaf ℝ qq11 qq1000 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq1002 := Cash.Proof.pre (Cash.L.Lg qq914) 1 Cash.Proof.eps
                                                                                let qq1003 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1002
                                                                                have qq1004 := Cash.Proof.left0 _ _ _ _ _ qq1001 (@Cash.Proof.azl ℝ qq11 qq1003)
                                                                                have qq1005 := @Cash.Proof.cLeaf ℝ qq11 qq1000 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1006 := @Cash.Proof.cLeaf ℝ qq11 qq1002 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1007 := Cash.Proof.both _ _ _ _ _ _ _ qq1005 qq1006 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq1008 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1000
                                                                                let qq1009 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq1002
                                                                                let qq1010 := Cash.Proof.node qq1008 qq1009
                                                                                have qq1011 := Cash.L.negD _ _ _ qq1007 (@Cash.L.topD ℝ qq11 qq1010)
                                                                                have qq1013 := fun (qq912 : Cash.L.D qq914 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq915 qq998 qq999 qq1004 _ _ 5 7 qq912
                                                                                  (Cash.L.refute _ _ qq976) qq997 qq1011 (@Eq.refl Bool true)
                                                                                have qq1014 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq429 _ _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq429)
                                                                                  (@Cash.Proof.normNeg ℝ _ _ qq914 _ (@Cash.Proof.normAtom ℝ qq11 (Nat.cast qq3.n)) qq993) (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right qq990))
                                                                                have qq1015 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ qq914 _ _ _ _ qq995 qq906 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (Cash.L.packD _ _ qq1014)
                                                                                have qq1016 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq429) (@Cash.Proof.normAtom ℝ qq11 (Real.log qq429))
                                                                                have qq1017 := @Cash.Proof.cLeaf ℝ qq11 qq905 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1018 := @Cash.Proof.left1 ℝ _ qq914 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq905) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq905) Cash.Proof.z qq914 qq1017
                                                                                  (@Cash.Proof.azr ℝ qq11 qq914)
                                                                                let qq1019 := Cash.Proof.pre (Real.log qq429) 1 Cash.Proof.eps
                                                                                have qq1020 := @Cash.Proof.cLeaf ℝ qq11 qq1019 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1021 := Cash.Proof.left0 _ _ _ _ _ qq1020 (@Cash.Proof.azl ℝ qq11 qq1003)
                                                                                have qq1022 := @Cash.Proof.cLeaf ℝ qq11 qq1019 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                let qq1023 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1019
                                                                                have qq1024 := @Cash.Proof.both ℝ _ qq1023 qq1009 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1019) qq1003 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1022 qq1006
                                                                                  (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq1025 := Cash.Proof.node qq1023 qq1009
                                                                                have qq1026 := Cash.L.negD _ _ _ qq1024 (@Cash.L.topD ℝ qq11 qq1025)
                                                                                have qq1028 := fun (qq911 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq905) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq915 qq1016 qq1018 qq1021 _ _ 6 7
                                                                                  (Cash.L.refute _ _ qq1013) qq911 qq1015 qq1026 (@Eq.refl Bool true)
                                                                                have qq1029 := Cash.L.negD _ _ _ qq906 (Cash.L.refute _ _ qq1028)
                                                                                have qq1031 := fun (qq904 : qq429 ≤ 0) => have qq910 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq909 qq904 :); have qq1030 := (Cash.L.intersect _ 5 2
                                                                                  (Cash.L.packD _ _ qq910) qq1029 :); (Cash.L.botD _ qq1030 :)
                                                                                have qq1032 := fun (qq898 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 1 Cash.Proof.eps)) 6) => have qq903 := (fun (qq900 : 0 < qq429⁻¹) =>
                                                                                  have qq901 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq429 qq429 _ _
                                                                                  (@Cash.Proof.normAtom ℝ _ qq429) (@Cash.Proof.normAtom ℝ _ qq429) (@Cash.Proof.normAtom ℝ qq11 qq430)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                  (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq900 :); have qq902 := (Cash.L.intersect _ 1 _
                                                                                  (Cash.L.packD _ _ qq901) qq898 :); (Cash.L.botD _ qq902 :) :); (Or.elim (And.left qq899) qq903 qq1031 :)
                                                                                have qq1034 := fun (qq896 : Cash.L.D qq897 6) => Cash.L.Product.conflict _ _ _ qq478 _ _ _ (Cash.L.refute _ _ qq1032) (Cash.L.refute _ _ qq1032) qq896 rfl
                                                                                have qq1036 := fun (qq894 : Cash.L.D qq895 6) => Cash.L.Product.conflict _ _ _ qq493 _ _ _ (Cash.L.refute _ _ qq1034) (Cash.L.refute _ _ qq1032) qq894 rfl
                                                                                have qq1038 := fun (qq893 : Cash.L.D qq697 6) => Cash.L.Product.conflict _ _ _ qq496 _ _ _ (Cash.L.refute _ _ qq1036) (Cash.L.refute _ _ qq1036) qq893 rfl
                                                                                have qq1040 := fun (qq892 : Cash.L.D qq699 6) => Cash.L.Product.conflict _ _ _ qq498 _ _ _ (Cash.L.refute _ _ qq1038) (Cash.L.refute _ _ qq1038) qq892 rfl
                                                                                have qq1042 := fun (qq890 : Cash.L.D qq891 6) => Cash.L.Product.conflict _ _ _ qq501 _ _ _ (Cash.L.refute _ _ qq1040) (Cash.L.refute _ _ qq1040) qq890 rfl
                                                                                have qq1044 := fun (qq889 : Cash.L.D qq874 6) => Cash.L.Product.conflict _ _ _ qq503 _ _ _ (Cash.L.refute _ _ qq1042) (Cash.L.refute _ _ qq1042) qq889 rfl
                                                                                have qq1045 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq507 rfl
                                                                                have qq1047 := fun (qq887 : Cash.L.D qq888 6) => Cash.L.Product.conflict _ _ _ qq1045 _ _ _ (Cash.L.refute _ _ qq188) (Cash.L.refute _ _ qq1044) qq887
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1048 := @Cash.L.weaken ℝ _ qq888 1 3 rfl (Cash.L.refute _ _ qq1047)
                                                                                have qq1049 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨4, 0, 0⟩) rfl) qq886 qq1048
                                                                                have qq1050 := fun (qq871 : Cash.L.D qq876 3) => Cash.L.orClash _ _ _ _ qq885 qq1049 qq871
                                                                                have qq1051 := @Cash.L.unpackD ℝ qq11 qq876 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1050)
                                                                                have qq1052 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq543) rfl
                                                                                have qq1053 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq873) rfl
                                                                                have qq1054 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq875) rfl
                                                                                have qq1055 := Cash.Proof.mulL _ _ _ _ _ _ qq1053 qq1054 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq1056 := Cash.Proof.leaf ⟨0, 17857, 25474662399751223⟩ qq543
                                                                                let qq1057 := Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq873
                                                                                let qq1058 := Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq875
                                                                                have qq1059 := @Cash.Proof.aj ℝ qq11 qq1056 (Cash.Proof.node qq1057 qq1058)
                                                                                have qq1060 := Cash.Proof.heqMul _ _ _ qq1051 (Cash.Proof.mulL _ _ _ _ _ _ qq1052 qq1055 qq1059)
                                                                                have qq1061 := Cash.Proof.hadd _ _ _ _ _ qq870 qq1060 (@Cash.Proof.both ℝ _ qq867 qq868 qq1056 _ _ _ _ (@Cash.Proof.aj ℝ _ qq867 qq1056)
                                                                                  (@Cash.Proof.right1 ℝ _ qq1057 qq1058 qq868 _ _ (@Cash.Proof.ajs ℝ _ qq868 qq1058) (@Cash.Proof.aj ℝ _ qq1057 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1064 := fun (qq1062 : Cash.L.D qq1010 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq915 qq998 qq999 qq1004 _ _ 5 2 (@Cash.L.topD ℝ qq11 qq914)
                                                                                  (Cash.L.refute _ _ qq976) qq997 (@Cash.L.negD ℝ _ qq1010 _ 1 qq1007 qq1062) rfl
                                                                                have qq1065 := Cash.L.negD _ _ _ qq1007 (Cash.L.refute _ _ qq1064)
                                                                                have qq1066 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1000) qq1003) Cash.Proof.Kind.ge qq1065
                                                                                have qq1067 := @Cash.Proof.hpos ℝ qq11 (⟨71428, 0, 3184332799968902⟩) rfl
                                                                                have qq1068 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨71428, 0, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1000) rfl
                                                                                have qq1069 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨71428, 0, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1002) rfl
                                                                                have qq1070 := Cash.Proof.mulL _ _ _ _ _ _ qq1068 qq1069 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1071 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1061 (Cash.Proof.hmul _ _ _ _ _ qq1066 qq1067 qq1070)
                                                                                  (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq1057 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq1057 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                  (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1072 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq891
                                                                                have qq1073 := @Cash.Proof.aLeaf ℝ qq11 qq704 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1074 := @Cash.Proof.cLeaf ℝ qq11 qq704 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1075 := Cash.Proof.pre (Cash.L.Lg qq891) 1 Cash.Proof.eps
                                                                                let qq1076 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1075
                                                                                have qq1077 := Cash.Proof.left0 _ _ _ _ _ qq1074 (@Cash.Proof.azl ℝ qq11 qq1076)
                                                                                have qq1078 := Cash.L.sqLinked _ _ _ _ _ _ qq700 qq1072 qq501 qq1073 qq1077
                                                                                have qq1079 := @Cash.Proof.cLeaf ℝ qq11 qq1075 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1080 := Cash.Proof.both _ _ _ _ _ _ _ qq1074 qq1079 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1081 := Cash.L.negD _ _ 4 qq1080 (Cash.L.packD _ _ qq1078)
                                                                                have qq1082 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq704) rfl
                                                                                have qq1083 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1075) rfl
                                                                                let qq1084 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1075
                                                                                have qq1085 := Cash.Proof.mulL _ _ _ _ _ _ qq1082 qq1083 (@Cash.Proof.aj ℝ qq11 qq705 qq1084)
                                                                                have qq1086 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1085 qq1081
                                                                                have qq1087 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq705 qq1084) Cash.Proof.Kind.eq qq1086
                                                                                have qq1088 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 6368665599937805⟩) (⟨17857, 0, 6368665599937805⟩) (@Cash.Proof.epsR ℝ qq11 qq704) rfl
                                                                                have qq1089 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 6368665599937805⟩) (⟨0, 17857, 12737331199875611⟩) (@Cash.Proof.epsR ℝ qq11 qq1075) rfl
                                                                                let qq1090 := Cash.Proof.leaf ⟨17857, 0, 6368665599937805⟩ qq704
                                                                                let qq1091 := Cash.Proof.leaf ⟨0, 17857, 12737331199875611⟩ qq1075
                                                                                have qq1092 := Cash.Proof.mulL _ _ _ _ _ _ qq1088 qq1089 (@Cash.Proof.aj ℝ qq11 qq1090 qq1091)
                                                                                have qq1093 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq107
                                                                                have qq1094 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq105
                                                                                let qq1095 := Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps
                                                                                have qq1096 := @Cash.Proof.aLeaf ℝ qq11 qq1095 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1097 := @Cash.Proof.cLeaf ℝ qq11 qq1095 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1098 := Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps
                                                                                let qq1099 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1098
                                                                                have qq1100 := Cash.Proof.left1 _ _ _ _ _ qq1097 (@Cash.Proof.azr ℝ qq11 qq1099)
                                                                                have qq1101 := Cash.L.sqLinked _ _ _ _ _ _ qq1093 qq1094 qq249 qq1096 qq1100
                                                                                have qq1102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨365711360000, 0, 3184332799968902⟩) (⟨365711360000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1098)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1103 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨365711360000, 0, 3184332799968902⟩) (⟨0, 731422720000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1095)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1104 := Cash.Proof.leaf ⟨365711360000, 0, 3184332799968902⟩ qq1098
                                                                                let qq1105 := Cash.Proof.leaf ⟨0, 731422720000, 3184332799968902⟩ qq1095
                                                                                have qq1106 := Cash.Proof.mulL _ _ _ _ _ _ qq1102 qq1103 (@Cash.Proof.aj ℝ qq11 qq1104 qq1105)
                                                                                have qq1107 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1101)) qq1106
                                                                                let qq1109 := Cash.Proof.pre (Real.log qq430) 1 Cash.Proof.eps
                                                                                let qq1110 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1109
                                                                                let qq1111 := Cash.Proof.pre (Cash.L.Lg qq895) 1 Cash.Proof.eps
                                                                                let qq1112 := Cash.Proof.pre (Cash.L.Lg qq897) 1 Cash.Proof.eps
                                                                                let qq1113 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1112
                                                                                let qq1114 := Cash.Proof.node (Cash.Proof.node qq1110 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1111)) qq1113
                                                                                have qq1115 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq897
                                                                                have qq1116 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq895
                                                                                have qq1117 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq11 qq430) (@Cash.Proof.normAtom ℝ _ _)
                                                                                have qq1118 := @Cash.Proof.cLeaf ℝ qq11 qq1112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1119 := @Cash.Proof.cLeaf ℝ qq11 qq1109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq1120 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1111
                                                                                have qq1121 := Cash.Proof.left0 _ _ _ _ _ qq1119 (@Cash.Proof.azl ℝ qq11 qq1120)
                                                                                have qq1122 := Cash.Proof.both _ _ _ _ _ _ _ qq1121 qq1118 (@Cash.Proof.azr ℝ qq11 qq1120)
                                                                                have qq1123 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1115 qq1117 qq1116 qq493 (@Cash.Proof.ajs ℝ qq11 qq1113 qq1110) qq1122
                                                                                have qq1124 := @Cash.L.weaken ℝ _ qq895 1 3 rfl (Cash.L.refute _ _ qq1036)
                                                                                have qq1125 := @Cash.Proof.cLeaf ℝ qq11 qq1112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1126 := @Cash.Proof.cLeaf ℝ qq11 qq1109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1127 := @Cash.Proof.cLeaf ℝ qq11 qq1111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1128 := @Cash.Proof.both ℝ _ qq1110 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1111) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1109) qq1120 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1126 qq1127 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1129 := Cash.Proof.both _ _ _ _ _ _ _ qq1128 qq1125 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1131 := fun (qq1108 : Cash.L.D qq1114 3) => Cash.L.orClash _ _ _ _ qq1123 qq1124 (Cash.L.negD _ _ _ qq1129 qq1108)
                                                                                have qq1132 := @Cash.L.unpackD ℝ qq11 qq1114 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1131)
                                                                                have qq1133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨35714, 0, 3184332799968902⟩) (⟨35714, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                have qq1134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨35714, 0, 3184332799968902⟩) (⟨35714, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1109)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨35714, 0, 3184332799968902⟩) (⟨0, 35714, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1111) rfl
                                                                                let qq1136 := Cash.Proof.leaf ⟨35714, 0, 3184332799968902⟩ qq1109
                                                                                let qq1137 := Cash.Proof.leaf ⟨0, 35714, 3184332799968902⟩ qq1111
                                                                                have qq1138 := Cash.Proof.mulL _ _ _ _ _ _ qq1134 qq1135 (@Cash.Proof.aj ℝ qq11 qq1136 qq1137)
                                                                                let qq1139 := Cash.Proof.leaf ⟨35714, 0, 3184332799968902⟩ qq1112
                                                                                have qq1140 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1136 qq1137) qq1139
                                                                                have qq1141 := Cash.Proof.heqMul _ _ _ qq1132 (Cash.Proof.mulL _ _ _ _ _ _ qq1138 qq1133 qq1140)
                                                                                have qq1142 := Cash.Proof.hadd _ _ _ _ _ qq1107 qq1141 (@Cash.Proof.both ℝ _ qq1104 qq1105 _ qq1139 _ _ _ (@Cash.Proof.right1 ℝ _ qq1136 qq1137 qq1104 _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1104 qq1137) (@Cash.Proof.aj ℝ _ qq1136 _)) (@Cash.Proof.ajs ℝ _ qq1105 qq1139) (@Cash.Proof.aj ℝ _ _ _))
                                                                                let qq1143 := Cash.Proof.node qq1104 qq1137
                                                                                let qq1144 := Cash.Proof.node qq1091 qq1143
                                                                                have qq1145 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1091 qq1143) (@Cash.Proof.aj ℝ qq11 qq1136 qq1144)
                                                                                let qq1146 := Cash.Proof.node qq1136 qq1144
                                                                                let qq1147 := Cash.Proof.node qq1139 qq1105
                                                                                have qq1148 := Cash.Proof.right0 _ _ _ _ _ qq1145 (@Cash.Proof.aj ℝ qq11 qq1146 qq1147)
                                                                                have qq1149 := @Cash.Proof.aj ℝ qq11 qq1090 (Cash.Proof.node qq1146 qq1147)
                                                                                have qq1150 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1087 qq1092) qq1142 (Cash.Proof.left1 _ _ _ _ _ qq1148 qq1149)
                                                                                have qq1151 := @Cash.Proof.aLeaf ℝ qq11 qq1109 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1152 := @Cash.Proof.cLeaf ℝ qq11 qq1109 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1153 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1109) qq1113 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1109) Cash.Proof.z qq1113 qq1152
                                                                                  (@Cash.Proof.azl ℝ qq11 qq1113)
                                                                                have qq1154 := Cash.L.sqLinked _ _ _ _ _ _ qq1117 qq1115 qq478 qq1151 qq1153
                                                                                have qq1155 := Cash.Proof.both _ _ _ _ _ _ _ qq1152 qq1125 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1156 := Cash.L.negD _ _ 4 qq1155 (Cash.L.packD _ _ qq1154)
                                                                                have qq1157 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1109) rfl
                                                                                have qq1158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                let qq1159 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1112
                                                                                have qq1160 := Cash.Proof.mulL _ _ _ _ _ _ qq1157 qq1158 (@Cash.Proof.aj ℝ qq11 qq1110 qq1159)
                                                                                have qq1161 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1160 qq1156
                                                                                have qq1162 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1110 qq1159) Cash.Proof.Kind.eq qq1161
                                                                                have qq1163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨35714, 0, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                have qq1164 := Cash.Proof.mulL _ _ _ _ _ _ qq1134 qq1163 (@Cash.Proof.aj ℝ _ qq1136 _)
                                                                                have qq1165 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq109
                                                                                have qq1166 := @Cash.Proof.aLeaf ℝ qq11 qq787 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1167 := @Cash.Proof.cLeaf ℝ qq11 qq787 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1168 := Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps
                                                                                let qq1169 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1168
                                                                                have qq1170 := Cash.Proof.left0 _ _ _ _ _ qq1167 (@Cash.Proof.azl ℝ qq11 qq1169)
                                                                                have qq1171 := Cash.L.sqLinked _ _ _ _ _ _ qq783 qq1165 qq241 qq1166 qq1170
                                                                                have qq1172 := @Cash.Proof.cLeaf ℝ qq11 qq1168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1173 := Cash.Proof.both _ _ _ _ _ _ _ qq1167 qq1172 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1174 := Cash.L.negD _ _ 4 qq1173 (Cash.L.packD _ _ qq1171)
                                                                                have qq1175 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq787) rfl
                                                                                have qq1176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1168) rfl
                                                                                let qq1177 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1168
                                                                                have qq1178 := Cash.Proof.mulL _ _ _ _ _ _ qq1175 qq1176 (@Cash.Proof.aj ℝ qq11 qq788 qq1177)
                                                                                have qq1179 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1178 qq1174
                                                                                have qq1180 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq788 qq1177) Cash.Proof.Kind.eq qq1179
                                                                                have qq1181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1462845440000, 3184332799968902⟩) (⟨0, 1462845440000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq787) rfl
                                                                                have qq1182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1462845440000, 3184332799968902⟩) (⟨731422720000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1168) rfl
                                                                                let qq1183 := Cash.Proof.leaf ⟨0, 1462845440000, 3184332799968902⟩ qq787
                                                                                let qq1184 := Cash.Proof.leaf ⟨731422720000, 0, 3184332799968902⟩ qq1168
                                                                                have qq1185 := Cash.Proof.mulL _ _ _ _ _ _ qq1181 qq1182 (@Cash.Proof.aj ℝ qq11 qq1183 qq1184)
                                                                                have qq1186 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1162 qq1164) (Cash.Proof.heqMul _ _ _ qq1180 qq1185)
                                                                                  (@Cash.Proof.right1 ℝ _ qq1183 qq1184 _ _ _ (@Cash.Proof.left0 ℝ _ qq1136 _ qq1184 _ _ (@Cash.Proof.aj ℝ _ qq1136 qq1184) (@Cash.Proof.aj ℝ _ _ _))
                                                                                  (@Cash.Proof.aj ℝ _ qq1183 _))
                                                                                have qq1187 := @Cash.Proof.aLeaf ℝ qq11 qq1109 (⟨35714, 0, 3184332799968902⟩) (⟨35714, 0, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) rfl
                                                                                let qq1188 := Cash.Proof.leaf ⟨71428, 0, 3184332799968902⟩ qq1109
                                                                                let qq1189 := Cash.Proof.node qq1144 qq1184
                                                                                have qq1190 := Cash.Proof.both _ _ _ _ _ _ _ qq1187 (@Cash.Proof.aj ℝ qq11 qq1144 qq1184) (@Cash.Proof.aj ℝ qq11 qq1188 qq1189)
                                                                                have qq1191 := @Cash.Proof.aLeaf ℝ qq11 qq1112 (⟨35714, 0, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) (⟨17857, 0, 3184332799968902⟩) rfl
                                                                                let qq1192 := Cash.Proof.leaf ⟨17857, 0, 3184332799968902⟩ qq1112
                                                                                have qq1193 := Cash.Proof.left0 _ _ _ _ _ qq1191 (@Cash.Proof.aj ℝ qq11 qq1192 qq1105)
                                                                                let qq1194 := Cash.Proof.node qq1188 qq1189
                                                                                let qq1195 := Cash.Proof.node qq1192 qq1105
                                                                                have qq1196 := Cash.Proof.both _ _ _ _ _ _ _ qq1190 qq1193 (@Cash.Proof.aj ℝ qq11 qq1194 qq1195)
                                                                                let qq1197 := Cash.Proof.node qq1090 qq1183
                                                                                have qq1198 := @Cash.Proof.aj ℝ qq11 qq1197 (Cash.Proof.node qq1194 qq1195)
                                                                                have qq1199 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1090 qq1183) qq1196 qq1198
                                                                                have qq1200 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1150 qq1186 qq1199
                                                                                let qq1201 := Cash.Proof.node qq867 qq1056
                                                                                let qq1202 := Cash.Proof.node qq1201 qq1188
                                                                                have qq1203 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1201 qq1188) (@Cash.Proof.aj ℝ qq11 qq1202 qq1189)
                                                                                let qq1204 := Cash.Proof.node qq1202 qq1189
                                                                                have qq1205 := Cash.Proof.right0 _ _ _ _ _ qq1203 (@Cash.Proof.aj ℝ qq11 qq1204 qq1195)
                                                                                let qq1206 := Cash.Proof.node qq1204 qq1195
                                                                                have qq1207 := Cash.Proof.right1 _ _ _ _ _ qq1205 (@Cash.Proof.aj ℝ qq11 qq1197 qq1206)
                                                                                let qq1208 := Cash.Proof.leaf ⟨0, 71428, 3184332799968902⟩ qq1000
                                                                                let qq1209 := Cash.Proof.leaf ⟨71428, 0, 3184332799968902⟩ qq1002
                                                                                let qq1210 := Cash.Proof.node qq1058 qq868
                                                                                have qq1211 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1197 qq1206) (Cash.Proof.node (Cash.Proof.node qq1208 qq1057) (Cash.Proof.node qq1209 qq1210))
                                                                                have qq1212 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1071 qq1200 (Cash.Proof.left0 _ _ _ _ _ qq1207 qq1211)
                                                                                let qq1214 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq676
                                                                                let qq1215 := Cash.Proof.pre (Cash.L.Lg qq934) 1 Cash.Proof.eps
                                                                                let qq1216 := Cash.Proof.node qq1214 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1215) qq57)
                                                                                have qq1217 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq934
                                                                                let qq1218 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1215
                                                                                have qq1219 := @Cash.Proof.cLeaf ℝ qq11 qq1215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1220 := Cash.Proof.both _ _ _ _ _ _ _ qq1219 qq67 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1221 := Cash.Proof.left1 _ _ _ _ _ qq1220 (@Cash.Proof.azr ℝ qq11 qq1214)
                                                                                have qq1222 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1217 qq60 qq671 qq940 (@Cash.Proof.aj ℝ qq11 qq1218 qq65) qq1221
                                                                                have qq1223 := @Cash.L.weaken ℝ _ qq670 1 3 rfl (Cash.L.refute _ _ qq942)
                                                                                have qq1224 := fun (qq1213 : Cash.L.D qq1216 3) => Cash.L.orClash _ _ _ _ qq1222 qq1223 qq1213
                                                                                have qq1225 := @Cash.L.unpackD ℝ qq11 qq1216 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1224)
                                                                                have qq1226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨36571136, 0, 3184332799968902⟩) (⟨36571136, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq676) rfl
                                                                                have qq1227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨36571136, 0, 3184332799968902⟩) (⟨0, 36571136, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1215) rfl
                                                                                have qq1228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨36571136, 0, 3184332799968902⟩) (⟨0, 36571136, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq1229 := Cash.Proof.mulL _ _ _ _ _ _ qq1227 qq1228 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq1230 := Cash.Proof.leaf ⟨36571136, 0, 3184332799968902⟩ qq676
                                                                                let qq1231 := Cash.Proof.leaf ⟨0, 36571136, 3184332799968902⟩ qq1215
                                                                                let qq1232 := Cash.Proof.leaf ⟨0, 36571136, 3184332799968902⟩ qq56
                                                                                have qq1233 := @Cash.Proof.aj ℝ qq11 qq1230 (Cash.Proof.node qq1231 qq1232)
                                                                                have qq1234 := Cash.Proof.heqMul _ _ _ qq1225 (Cash.Proof.mulL _ _ _ _ _ _ qq1226 qq1229 qq1233)
                                                                                let qq1235 := Cash.Proof.node qq1204 qq1230
                                                                                have qq1236 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1204 qq1230) (@Cash.Proof.aj ℝ qq11 qq1235 qq1195)
                                                                                let qq1237 := Cash.Proof.node qq1235 qq1195
                                                                                have qq1238 := Cash.Proof.left1 _ _ _ _ _ qq1236 (@Cash.Proof.aj ℝ qq11 qq1197 qq1237)
                                                                                let qq1239 := Cash.Proof.node qq1057 qq1231
                                                                                have qq1240 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1057 qq1231) (@Cash.Proof.aj ℝ qq11 qq1208 qq1239)
                                                                                let qq1241 := Cash.Proof.node qq1232 qq1209
                                                                                have qq1242 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1209 qq1232) (@Cash.Proof.aj ℝ qq11 qq1241 qq1210)
                                                                                let qq1243 := Cash.Proof.node qq1208 qq1239
                                                                                let qq1244 := Cash.Proof.node qq1241 qq1210
                                                                                have qq1245 := Cash.Proof.both _ _ _ _ _ _ _ qq1240 qq1242 (@Cash.Proof.aj ℝ qq11 qq1243 qq1244)
                                                                                have qq1246 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1197 qq1237) (Cash.Proof.node qq1243 qq1244)
                                                                                have qq1247 := Cash.Proof.both _ _ _ _ _ _ _ qq1238 qq1245 qq1246
                                                                                have qq1248 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1212 qq1234 qq1247
                                                                                have qq1249 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq129
                                                                                have qq1250 := @Cash.Proof.aLeaf ℝ qq11 qq170 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1251 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1252 := Cash.Proof.pre (Cash.L.Lg qq129) 1 Cash.Proof.eps
                                                                                let qq1253 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1252
                                                                                have qq1254 := Cash.Proof.left1 _ _ _ _ _ qq1251 (@Cash.Proof.azr ℝ qq11 qq1253)
                                                                                have qq1255 := Cash.L.sqLinked _ _ _ _ _ _ qq133 qq1249 qq190 qq1250 qq1254
                                                                                have qq1256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨114284800000000, 0, 3184332799968902⟩) (⟨114284800000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1252) (@Eq.refl Bool true)
                                                                                have qq1257 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨114284800000000, 0, 3184332799968902⟩) (⟨0, 228569600000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                let qq1258 := Cash.Proof.leaf ⟨114284800000000, 0, 3184332799968902⟩ qq1252
                                                                                let qq1259 := Cash.Proof.leaf ⟨0, 228569600000000, 3184332799968902⟩ qq170
                                                                                have qq1260 := Cash.Proof.mulL _ _ _ _ _ _ qq1256 qq1257 (@Cash.Proof.aj ℝ qq11 qq1258 qq1259)
                                                                                have qq1261 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1255)) qq1260
                                                                                have qq1262 := @Cash.Proof.aLeaf ℝ qq11 qq1111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1263 := @Cash.Proof.cLeaf ℝ qq11 qq1111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1264 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq701)
                                                                                have qq1265 := Cash.L.sqLinked _ _ _ _ _ _ qq1116 qq698 qq496 qq1262 (Cash.Proof.left0 _ _ _ _ _ qq1263 qq1264)
                                                                                have qq1266 := @Cash.Proof.cLeaf ℝ qq11 qq701 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1267 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1111) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq701) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1111) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq701) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1263 qq1266 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1268 := Cash.L.negD _ _ 4 qq1267 (Cash.L.packD _ _ qq1265)
                                                                                have qq1269 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1111) rfl
                                                                                have qq1270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq701) rfl
                                                                                let qq1271 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq701
                                                                                have qq1272 := Cash.Proof.mulL _ _ _ _ _ _ qq1269 qq1270 (@Cash.Proof.aj ℝ qq11 qq1120 qq1271)
                                                                                have qq1273 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1272 qq1268
                                                                                have qq1274 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1120 qq1271) Cash.Proof.Kind.eq qq1273
                                                                                have qq1275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨35714, 0, 3184332799968902⟩) (⟨35714, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1111) rfl
                                                                                have qq1276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨35714, 0, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq701) rfl
                                                                                let qq1277 := Cash.Proof.leaf ⟨35714, 0, 3184332799968902⟩ qq1111
                                                                                let qq1278 := Cash.Proof.leaf ⟨0, 17857, 3184332799968902⟩ qq701
                                                                                have qq1279 := Cash.Proof.mulL _ _ _ _ _ _ qq1275 qq1276 (@Cash.Proof.aj ℝ qq11 qq1277 qq1278)
                                                                                have qq1280 := @Cash.Proof.aLeaf ℝ qq11 qq1112 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1281 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 4 Cash.Proof.eps)
                                                                                have qq1282 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq1281
                                                                                have qq1283 := @Cash.Proof.cLeaf ℝ qq11 qq1112 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1284 := Cash.Proof.pre (Cash.L.Lg qq1281) 1 Cash.Proof.eps
                                                                                let qq1285 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1284
                                                                                have qq1286 := Cash.Proof.left0 _ _ _ _ _ qq1283 (@Cash.Proof.azl ℝ qq11 qq1285)
                                                                                have qq1287 := Cash.L.sqLinked _ _ _ _ _ _ qq1115 qq1282 qq480 qq1280 qq1286
                                                                                have qq1288 := @Cash.Proof.cLeaf ℝ qq11 qq1284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1289 := Cash.Proof.both _ _ _ _ _ _ _ qq1283 qq1288 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1290 := Cash.L.negD _ _ 4 qq1289 (Cash.L.packD _ _ qq1287)
                                                                                have qq1291 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                have qq1292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq1293 := Cash.Proof.mulL _ _ _ _ _ _ qq1291 qq1292 (@Cash.Proof.aj ℝ _ qq1113 _)
                                                                                have qq1294 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1293 qq1290
                                                                                have qq1295 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1113 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1284)) Cash.Proof.Kind.eq qq1294
                                                                                have qq1296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                have qq1297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 3184332799968902⟩) (⟨17857, 0, 6368665599937805⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq1298 := Cash.Proof.mulL _ _ _ _ _ _ qq1296 qq1297 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1299 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1274 qq1279) (Cash.Proof.heqMul _ _ _ qq1295 qq1298) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                  (@Cash.Proof.left1 ℝ _ qq1277 qq1278 _ _ _ (@Cash.Proof.aj ℝ _ qq1278 _) (@Cash.Proof.aj ℝ _ qq1277 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                let qq1301 := Cash.Proof.node (Cash.Proof.node qq1169 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1095)) qq227
                                                                                have qq1302 := @Cash.Proof.cLeaf ℝ qq11 qq1168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq1303 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1095
                                                                                have qq1304 := Cash.Proof.left0 _ _ _ _ _ qq1302 (@Cash.Proof.azl ℝ qq11 qq1303)
                                                                                have qq1305 := Cash.Proof.both _ _ _ _ _ _ _ qq1304 qq632 (@Cash.Proof.azr ℝ qq11 qq1303)
                                                                                have qq1306 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1165 qq117 qq1093 qq245 (@Cash.Proof.aj ℝ qq11 qq1169 qq227) qq1305
                                                                                have qq1307 := @Cash.L.weaken ℝ _ qq107 1 3 rfl (Cash.L.refute _ _ qq247)
                                                                                have qq1308 := @Cash.Proof.cLeaf ℝ qq11 qq226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1309 := @Cash.Proof.cLeaf ℝ qq11 qq1095 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1310 := @Cash.Proof.both ℝ _ qq1169 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1095) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1168) qq1303 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1172 qq1309 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1311 := Cash.Proof.both _ _ _ _ _ _ _ qq1310 qq1308 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1313 := fun (qq1300 : Cash.L.D qq1301 3) => Cash.L.orClash _ _ _ _ qq1306 qq1307 (Cash.L.negD _ _ _ qq1311 qq1300)
                                                                                have qq1314 := @Cash.L.unpackD ℝ qq11 qq1301 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1313)
                                                                                have qq1315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 731422720000, 3184332799968902⟩) (⟨0, 731422720000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq1316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 731422720000, 3184332799968902⟩) (⟨0, 731422720000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1168) rfl
                                                                                have qq1317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 731422720000, 3184332799968902⟩) (⟨731422720000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1095) rfl
                                                                                let qq1318 := Cash.Proof.leaf ⟨0, 731422720000, 3184332799968902⟩ qq1168
                                                                                let qq1319 := Cash.Proof.leaf ⟨731422720000, 0, 3184332799968902⟩ qq1095
                                                                                have qq1320 := Cash.Proof.mulL _ _ _ _ _ _ qq1316 qq1317 (@Cash.Proof.aj ℝ qq11 qq1318 qq1319)
                                                                                have qq1321 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1318 qq1319) (Cash.Proof.leaf ⟨0, 731422720000, 3184332799968902⟩ qq226)
                                                                                have qq1322 := Cash.Proof.heqMul _ _ _ qq1314 (Cash.Proof.mulL _ _ _ _ _ _ qq1320 qq1315 qq1321)
                                                                                have qq1323 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1299 qq1322 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq1277 _ qq1318 qq1319 _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1277 qq1318) (@Cash.Proof.aj ℝ _ _ qq1319) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1324 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1261 qq1323 (@Cash.Proof.both ℝ _ qq1258 qq1259 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq1258 _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1258 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ qq1259 _ _ (@Cash.Proof.aj ℝ _ qq1259 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                  (@Cash.Proof.aj ℝ _ _ _))
                                                                                let qq1326 := Cash.Proof.node (Cash.Proof.node qq1099 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq724)) qq227
                                                                                have qq1327 := @Cash.Proof.cLeaf ℝ qq11 qq1098 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq1328 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq724
                                                                                have qq1329 := Cash.Proof.left0 _ _ _ _ _ qq1327 (@Cash.Proof.azl ℝ qq11 qq1328)
                                                                                have qq1330 := Cash.Proof.both _ _ _ _ _ _ _ qq1329 qq632 (@Cash.Proof.azr ℝ qq11 qq1328)
                                                                                have qq1331 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1094 qq117 qq723 qq253 (@Cash.Proof.aj ℝ qq11 qq1099 qq227) qq1330
                                                                                have qq1332 := @Cash.L.weaken ℝ _ qq103 1 3 rfl (Cash.L.refute _ _ qq255)
                                                                                have qq1333 := @Cash.Proof.cLeaf ℝ qq11 qq1098 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1334 := @Cash.Proof.cLeaf ℝ qq11 qq724 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1335 := @Cash.Proof.both ℝ _ qq1099 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq724) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1098) qq1328 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1333 qq1334 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1336 := Cash.Proof.both _ _ _ _ _ _ _ qq1335 qq1308 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1338 := fun (qq1325 : Cash.L.D qq1326 3) => Cash.L.orClash _ _ _ _ qq1331 qq1332 (Cash.L.negD _ _ _ qq1336 qq1325)
                                                                                have qq1339 := @Cash.L.unpackD ℝ qq11 qq1326 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1338)
                                                                                have qq1340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 365711360000, 3184332799968902⟩) (⟨0, 365711360000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq1341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 365711360000, 3184332799968902⟩) (⟨0, 365711360000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1098) rfl
                                                                                have qq1342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 365711360000, 3184332799968902⟩) (⟨365711360000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq724) rfl
                                                                                let qq1343 := Cash.Proof.leaf ⟨0, 365711360000, 3184332799968902⟩ qq1098
                                                                                let qq1344 := Cash.Proof.leaf ⟨365711360000, 0, 3184332799968902⟩ qq724
                                                                                have qq1345 := Cash.Proof.mulL _ _ _ _ _ _ qq1341 qq1342 (@Cash.Proof.aj ℝ qq11 qq1343 qq1344)
                                                                                let qq1346 := Cash.Proof.leaf ⟨0, 365711360000, 3184332799968902⟩ qq226
                                                                                have qq1347 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1343 qq1344) qq1346
                                                                                have qq1348 := Cash.Proof.heqMul _ _ _ qq1339 (Cash.Proof.mulL _ _ _ _ _ _ qq1345 qq1340 qq1347)
                                                                                have qq1349 := @Cash.Proof.hpos ℝ qq11 (⟨50000000, 0, 34657358⟩) rfl
                                                                                have qq1350 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                have qq1351 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1352 := Cash.L.log2Lower _ _ qq12 (Cash.Proof.left0 _ _ _ _ _ qq1350 qq1351)
                                                                                have qq1353 := Cash.Proof.both _ _ _ _ _ _ _ qq1350 qq29 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1354 := Cash.L.negD _ _ 1 qq1353 (Cash.L.packD _ _ qq1352)
                                                                                have qq1355 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq1356 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq23 rfl
                                                                                have qq1357 := Cash.Proof.mulL _ _ _ _ _ _ qq1355 qq1356 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1358 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                                  (⟨50000000, 0, 34657358⟩) rfl
                                                                                have qq1359 := Cash.Proof.both _ _ _ _ _ _ _ qq161 qq1358 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1360 := Cash.L.negD _ _ _ qq1359 (Cash.L.posScaleD _ _ _ 2 qq1349 qq1357 qq1354)
                                                                                have qq1361 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre
                                                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1360
                                                                                have qq1362 := @Cash.Proof.hpos ℝ qq11 (⟨165820002905730533350443037251, 0, 2412373333309774999999⟩) rfl
                                                                                have qq1363 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨165820002905730533350443037251, 0, 2412373333309774999999⟩)
                                                                                  (⟨0, 165820002905730533350443037251, 2412373333309774999999⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq1364 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨165820002905730533350443037251, 0, 2412373333309774999999⟩)
                                                                                  (⟨105260186268840384915358, 0, 1061444266656300⟩) qq23 rfl
                                                                                have qq1365 := Cash.Proof.mulL _ _ _ _ _ _ qq1363 qq1364 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1366 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1348 (Cash.Proof.hmul _ _ _ _ _ qq1361 qq1362 qq1365) (@Cash.Proof.left0 ℝ _ _ qq1346 _ _ _
                                                                                  (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq1346))
                                                                                have qq1367 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq89
                                                                                have qq1368 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq87
                                                                                let qq1369 := Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps
                                                                                have qq1370 := @Cash.Proof.aLeaf ℝ qq11 qq1369 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1371 := @Cash.Proof.cLeaf ℝ qq11 qq1369 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1372 := Cash.Proof.pre (Cash.L.Lg qq87) 1 Cash.Proof.eps
                                                                                let qq1373 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1372
                                                                                have qq1374 := Cash.Proof.left1 _ _ _ _ _ qq1371 (@Cash.Proof.azr ℝ qq11 qq1373)
                                                                                have qq1375 := Cash.L.sqLinked _ _ _ _ _ _ qq1367 qq1368 qq285 qq1370 qq1374
                                                                                have qq1376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5714240000, 0, 3184332799968902⟩) (⟨5714240000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1372)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1377 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5714240000, 0, 3184332799968902⟩) (⟨0, 11428480000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1369)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1378 := Cash.Proof.leaf ⟨5714240000, 0, 3184332799968902⟩ qq1372
                                                                                let qq1379 := Cash.Proof.leaf ⟨0, 11428480000, 3184332799968902⟩ qq1369
                                                                                have qq1380 := Cash.Proof.mulL _ _ _ _ _ _ qq1376 qq1377 (@Cash.Proof.aj ℝ qq11 qq1378 qq1379)
                                                                                have qq1381 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1375)) qq1380
                                                                                let qq1382 := Cash.Proof.node qq1344 qq1378
                                                                                have qq1383 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1344 qq1378) (@Cash.Proof.aj ℝ qq11 qq1343 qq1382)
                                                                                let qq1384 := Cash.Proof.node qq1343 qq1382
                                                                                have qq1385 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps)
                                                                                  (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1384
                                                                                have qq1386 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                                                  ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre
                                                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1384) (Cash.Proof.node qq1379 qq1346)
                                                                                have qq1387 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1383 qq1385) (@Cash.Proof.ajs ℝ qq11 qq1346 qq1379) qq1386
                                                                                have qq1388 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1366 qq1381 qq1387
                                                                                let qq1389 := Cash.Proof.node qq1343 qq1277
                                                                                have qq1390 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1277 qq1343) (@Cash.Proof.aj ℝ qq11 qq1389 qq1318)
                                                                                let qq1391 := Cash.Proof.node qq1258 (Cash.Proof.node (Cash.Proof.node qq1278 (Cash.Proof.leaf ⟨0, 17857, 3184332799968902⟩ qq1112)) qq1319)
                                                                                let qq1392 := Cash.Proof.node qq1389 qq1318
                                                                                let qq1393 := Cash.Proof.node qq1391 qq1382
                                                                                have qq1394 := Cash.Proof.both _ _ _ _ _ _ _ qq1390 (@Cash.Proof.aj ℝ qq11 qq1391 qq1382) (@Cash.Proof.aj ℝ qq11 qq1392 qq1393)
                                                                                let qq1395 := Cash.Proof.node qq1392 qq1393
                                                                                have qq1396 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps)
                                                                                  (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1395
                                                                                have qq1397 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 731422720000, 3184332799968902⟩) (⟨0, 365711360000, 3184332799968902⟩)
                                                                                  (⟨0, 365711360000, 1061444266656300⟩) rfl
                                                                                let qq1398 := Cash.Proof.node qq1259 qq1379
                                                                                let qq1399 := Cash.Proof.leaf ⟨0, 365711360000, 1061444266656300⟩ qq226
                                                                                have qq1400 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1259 qq1379) qq1397 (@Cash.Proof.aj ℝ qq11 qq1398 qq1399)
                                                                                let qq1401 := Cash.Proof.node qq1398 qq1399
                                                                                let qq1402 := Cash.Proof.leaf ⟨17857, 0, 6368665599937805⟩ qq1284
                                                                                have qq1403 := Cash.Proof.left0 _ _ _ _ _ qq1400 (@Cash.Proof.aj ℝ qq11 qq1401 qq1402)
                                                                                have qq1404 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                                                  ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre
                                                                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1395) (Cash.Proof.node qq1401 qq1402)
                                                                                have qq1405 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1394 qq1396) qq1403 qq1404
                                                                                have qq1406 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1324 qq1388 qq1405
                                                                                have qq1407 := @Cash.Proof.cLeaf ℝ qq11 qq1098 (⟨365711360000, 0, 3184332799968902⟩) (⟨0, 365711360000, 3184332799968902⟩) rfl
                                                                                have qq1408 := @Cash.Proof.cLeaf ℝ qq11 qq1111 (⟨0, 35714, 3184332799968902⟩) (⟨35714, 0, 3184332799968902⟩) rfl
                                                                                have qq1409 := @Cash.Proof.both ℝ _ qq1104 qq1137 qq1343 qq1277 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1407 qq1408 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1410 := @Cash.Proof.left1 ℝ _ qq1091 qq1143 qq1389 Cash.Proof.z qq1091 qq1409 (@Cash.Proof.azr ℝ qq11 qq1091)
                                                                                have qq1411 := @Cash.Proof.cLeaf ℝ qq11 qq1168 (⟨731422720000, 0, 3184332799968902⟩) (⟨0, 731422720000, 3184332799968902⟩) rfl
                                                                                have qq1412 := @Cash.Proof.both ℝ _ qq1144 qq1184 qq1389 qq1318 qq1091 Cash.Proof.z qq1091 qq1410 qq1411 (@Cash.Proof.azr ℝ qq11 qq1091)
                                                                                let qq1413 := Cash.Proof.node qq1202 qq1091
                                                                                have qq1414 := @Cash.Proof.left1 ℝ _ qq1202 qq1189 qq1392 qq1091 qq1413 qq1412 (@Cash.Proof.aj ℝ qq11 qq1202 qq1091)
                                                                                have qq1415 := @Cash.Proof.left0 ℝ _ qq1204 qq1230 qq1392 qq1413 (Cash.Proof.node qq1413 qq1230) qq1414 (@Cash.Proof.aj ℝ qq11 qq1413 qq1230)
                                                                                have qq1416 := @Cash.Proof.cLeaf ℝ qq11 qq1095 (⟨0, 731422720000, 3184332799968902⟩) (⟨731422720000, 0, 3184332799968902⟩) rfl
                                                                                have qq1417 := @Cash.Proof.cLeaf ℝ qq11 qq1112 (⟨17857, 0, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) rfl
                                                                                have qq1418 := @Cash.Proof.right1 ℝ _ qq1278 (Cash.Proof.leaf ⟨0, 17857, 3184332799968902⟩ qq1112) qq1192 Cash.Proof.z qq1278 qq1417
                                                                                  (@Cash.Proof.azr ℝ qq11 qq1278)
                                                                                have qq1419 := Cash.Proof.both _ _ _ _ _ _ _ qq1418 qq1416 (@Cash.Proof.azr ℝ qq11 qq1278)
                                                                                have qq1420 := Cash.Proof.right1 _ _ _ _ _ qq1419 (@Cash.Proof.aj ℝ qq11 qq1258 qq1278)
                                                                                let qq1421 := Cash.Proof.node qq1258 qq1278
                                                                                have qq1422 := Cash.Proof.right0 _ _ _ _ _ qq1420 (@Cash.Proof.aj ℝ qq11 qq1421 qq1382)
                                                                                have qq1423 := Cash.Proof.both _ _ _ _ _ _ _ qq1415 qq1422 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1424 := @Cash.Proof.ajs ℝ qq11 qq1090 (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1425 := Cash.Proof.node (Cash.Proof.leaf ⟨105260186268840384915358, 0, 1061444266656300⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1090
                                                                                have qq1426 := Cash.Proof.left0 _ _ _ _ _ qq1424 (@Cash.Proof.aj ℝ qq11 qq1425 qq1183)
                                                                                let qq1427 := Cash.Proof.node qq1425 qq1183
                                                                                have qq1428 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps) qq1427
                                                                                have qq1429 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps) qq1427)
                                                                                  (Cash.Proof.node (Cash.Proof.node qq1413 qq1230) (Cash.Proof.node qq1421 qq1382))
                                                                                have qq1430 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1426 qq1428) qq1423 qq1429
                                                                                let qq1431 := Cash.Proof.node qq1208 qq1259
                                                                                have qq1432 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1208 qq1259) (@Cash.Proof.aj ℝ qq11 qq1431 qq1379)
                                                                                let qq1433 := Cash.Proof.node qq1057 qq1399
                                                                                have qq1434 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1057 qq1399) (@Cash.Proof.aj ℝ qq11 qq1433 qq1231)
                                                                                let qq1435 := Cash.Proof.node qq1431 qq1379
                                                                                let qq1436 := Cash.Proof.node qq1433 qq1231
                                                                                have qq1437 := Cash.Proof.both _ _ _ _ _ _ _ qq1432 qq1434 (@Cash.Proof.aj ℝ qq11 qq1435 qq1436)
                                                                                let qq1438 := Cash.Proof.node qq1402 qq1241
                                                                                have qq1439 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1241 qq1402) (@Cash.Proof.aj ℝ qq11 qq1438 qq1210)
                                                                                have qq1440 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1435 qq1436) (Cash.Proof.node qq1438 qq1210)
                                                                                have qq1441 := Cash.Proof.both _ _ _ _ _ _ _ qq1437 qq1439 qq1440
                                                                                have qq1442 := Cash.Proof.both _ _ _ _ _ _ _ qq1430 qq1441 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1443 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1248 qq1406 qq1442
                                                                                have qq1444 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                  (⟨0, 315780554250770754795028, 3184332799968902⟩) (⟨105260186268840384915358, 0, 1061444266656300⟩) (⟨4555750399951046, 0, 3184332799968902⟩) rfl
                                                                                have qq1445 := @Cash.Proof.aj ℝ qq11 qq602 (Cash.Proof.leaf ⟨4555750399951046, 0, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1446 := Cash.Proof.node qq602 (Cash.Proof.leaf ⟨4555750399951046, 0, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1447 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1444 qq1445) (@Cash.Proof.aj ℝ qq11 qq615 qq1446)
                                                                                have qq1448 := @Cash.Proof.cLeaf ℝ qq11 qq704 (⟨0, 17857, 6368665599937805⟩) (⟨17857, 0, 6368665599937805⟩) rfl
                                                                                have qq1449 := @Cash.Proof.left1 ℝ _ qq830 qq710 qq1090 Cash.Proof.z qq830 qq1448 (@Cash.Proof.azr ℝ qq11 qq830)
                                                                                let qq1450 := Cash.Proof.node qq830 qq749
                                                                                have qq1451 := @Cash.Proof.left0 ℝ _ qq833 qq749 qq1090 qq830 qq1450 qq1449 (@Cash.Proof.aj ℝ qq11 qq830 qq749)
                                                                                let qq1452 := Cash.Proof.node qq615 qq1446
                                                                                have qq1453 := Cash.Proof.both _ _ _ _ _ _ _ qq1447 qq1451 (@Cash.Proof.aj ℝ qq11 qq1452 qq1450)
                                                                                have qq1454 := @Cash.Proof.cLeaf ℝ qq11 qq787 (⟨1462845440000, 0, 3184332799968902⟩) (⟨0, 1462845440000, 3184332799968902⟩) rfl
                                                                                let qq1455 := Cash.Proof.node qq1452 qq1450
                                                                                have qq1456 := Cash.Proof.both _ _ _ _ _ _ _ qq1453 qq1454 (@Cash.Proof.azr ℝ qq11 qq1455)
                                                                                have qq1457 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨165820002905730533350443037251, 0, 2412373333309774999999⟩)
                                                                                  (⟨0, 165820002905730533350443037251, 2412373333309774999999⟩) rfl
                                                                                have qq1458 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨165820002905730533350443037251, 0, 2412373333309774999999⟩ Cash.Proof.eps) qq552 (Cash.Proof.leaf
                                                                                  ⟨0, 165820002905730533350443037251, 2412373333309774999999⟩ Cash.Proof.eps) Cash.Proof.z qq552 qq1457 (@Cash.Proof.azl ℝ qq11 qq552)
                                                                                have qq1459 := Cash.Proof.left0 _ _ _ _ _ qq1458 (@Cash.Proof.aj ℝ qq11 qq552 qq579)
                                                                                have qq1460 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq552 qq579) qq1455
                                                                                have qq1461 := Cash.Proof.both _ _ _ _ _ _ _ qq1459 qq1456 qq1460
                                                                                have qq1462 := @Cash.Proof.cLeaf ℝ qq11 qq740 (⟨0, 9142784, 3184332799968902⟩) (⟨9142784, 0, 3184332799968902⟩) rfl
                                                                                have qq1463 := @Cash.Proof.cLeaf ℝ qq11 qq543 (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) rfl
                                                                                have qq1464 := @Cash.Proof.both ℝ _ qq750 qq594 qq867 qq1056 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1462 qq1463 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1465 := @Cash.Proof.right0 ℝ _ qq1201 qq1188 qq771 Cash.Proof.z qq1188 qq1464 (@Cash.Proof.azl ℝ qq11 qq1188)
                                                                                let qq1466 := Cash.Proof.node qq1188 qq1091
                                                                                have qq1467 := @Cash.Proof.right0 ℝ _ qq1202 qq1091 qq771 qq1188 qq1466 qq1465 (@Cash.Proof.aj ℝ qq11 qq1188 qq1091)
                                                                                have qq1468 := @Cash.Proof.cLeaf ℝ qq11 qq676 (⟨0, 36571136, 3184332799968902⟩) (⟨36571136, 0, 3184332799968902⟩) rfl
                                                                                have qq1469 := @Cash.Proof.both ℝ _ qq771 qq686 qq1413 qq1230 qq1466 Cash.Proof.z qq1466 qq1467 qq1468 (@Cash.Proof.azr ℝ qq11 qq1466)
                                                                                have qq1470 := @Cash.Proof.cLeaf ℝ qq11 qq701 (⟨17857, 0, 3184332799968902⟩) (⟨0, 17857, 3184332799968902⟩) rfl
                                                                                have qq1471 := @Cash.Proof.right1 ℝ _ qq1258 qq1278 qq711 Cash.Proof.z qq1258 qq1470 (@Cash.Proof.azr ℝ qq11 qq1258)
                                                                                have qq1472 := @Cash.Proof.cLeaf ℝ qq11 qq724 (⟨0, 365711360000, 3184332799968902⟩) (⟨365711360000, 0, 3184332799968902⟩) rfl
                                                                                have qq1473 := @Cash.Proof.right0 ℝ _ qq1344 qq1378 qq731 Cash.Proof.z qq1378 qq1472 (@Cash.Proof.azl ℝ qq11 qq1378)
                                                                                have qq1474 := @Cash.Proof.both ℝ _ qq711 qq731 qq1421 qq1382 qq1258 qq1378 (Cash.Proof.node qq1258 qq1378) qq1471 qq1473 (@Cash.Proof.aj ℝ qq11 qq1258 qq1378)
                                                                                have qq1475 := @Cash.Proof.aj ℝ qq11 qq1466 (Cash.Proof.node qq1258 qq1378)
                                                                                have qq1476 := Cash.Proof.both _ _ _ _ _ _ _ qq1469 qq1474 qq1475
                                                                                have qq1477 := Cash.Proof.both _ _ _ _ _ _ _ qq1461 qq1476 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1478 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 182855680000, 3184332799968902⟩) (⟨0, 365711360000, 1061444266656300⟩)
                                                                                  (⟨0, 1279989760000, 3184332799968902⟩) rfl
                                                                                let qq1479 := Cash.Proof.node qq549 qq1057
                                                                                let qq1480 := Cash.Proof.leaf ⟨0, 1279989760000, 3184332799968902⟩ qq226
                                                                                have qq1481 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq549 qq1057) qq1478 (@Cash.Proof.aj ℝ qq11 qq1479 qq1480)
                                                                                let qq1482 := Cash.Proof.node qq1231 qq558
                                                                                have qq1483 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq558 qq1231) (@Cash.Proof.aj ℝ qq11 qq1482 qq805)
                                                                                let qq1484 := Cash.Proof.node qq1482 qq805
                                                                                have qq1485 := Cash.Proof.left0 _ _ _ _ _ qq1483 (@Cash.Proof.aj ℝ qq11 qq1484 qq603)
                                                                                let qq1486 := Cash.Proof.node qq1479 qq1480
                                                                                let qq1487 := Cash.Proof.node qq1484 qq603
                                                                                have qq1488 := Cash.Proof.both _ _ _ _ _ _ _ qq1481 qq1485 (@Cash.Proof.aj ℝ qq11 qq1486 qq1487)
                                                                                let qq1489 := Cash.Proof.node qq1379 qq596
                                                                                have qq1490 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq596 qq1379) (@Cash.Proof.aj ℝ qq11 qq1431 qq1489)
                                                                                have qq1491 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1431 qq1489) (Cash.Proof.node qq1486 qq1487)
                                                                                have qq1492 := Cash.Proof.both _ _ _ _ _ _ _ qq1490 qq1488 qq1491
                                                                                have qq1493 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨0, 73142272, 3184332799968902⟩) (⟨0, 36571136, 3184332799968902⟩) (⟨0, 36571136, 1061444266656300⟩) rfl
                                                                                let qq1494 := Cash.Proof.leaf ⟨0, 36571136, 1061444266656300⟩ qq56
                                                                                have qq1495 := Cash.Proof.right0 _ _ _ _ _ qq1493 (@Cash.Proof.aj ℝ qq11 qq1494 qq1209)
                                                                                let qq1496 := Cash.Proof.node qq1494 qq1209
                                                                                have qq1497 := Cash.Proof.right1 _ _ _ _ _ qq1495 (@Cash.Proof.aj ℝ qq11 qq1402 qq1496)
                                                                                let qq1498 := Cash.Proof.node qq868 qq794
                                                                                have qq1499 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq794 qq868) (@Cash.Proof.aj ℝ qq11 qq1058 qq1498)
                                                                                have qq1500 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1402 qq1496) (Cash.Proof.node qq1058 qq1498)
                                                                                have qq1501 := Cash.Proof.both _ _ _ _ _ _ _ qq1497 qq1499 qq1500
                                                                                have qq1502 := Cash.Proof.both _ _ _ _ _ _ _ qq1492 qq1501 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1503 := Cash.Proof.both _ _ _ _ _ _ _ qq1477 qq1502 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1505 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ qq1023 _ (@Cash.Proof.normAtom ℝ qq11
                                                                                  (Real.log qq429)) qq1022) (@Cash.Proof.normNeg ℝ _ _ qq1110 _ (@Cash.Proof.normAtom ℝ _ _) qq1126) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right
                                                                                  (Cash.L.Rules.inv qq429)))
                                                                                have qq1506 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq1110 qq1023 _ _ _ qq1119 qq1020 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) (Cash.L.packD _ _ qq1505)
                                                                                have qq1507 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1110 qq1023) Cash.Proof.Kind.eq qq1506
                                                                                have qq1508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 71428, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1109) rfl
                                                                                have qq1509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 71428, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1019)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1510 := Cash.Proof.leaf ⟨0, 71428, 3184332799968902⟩ qq1109
                                                                                let qq1511 := Cash.Proof.leaf ⟨0, 71428, 3184332799968902⟩ qq1019
                                                                                have qq1512 := Cash.Proof.mulL _ _ _ _ _ _ qq1508 qq1509 (@Cash.Proof.aj ℝ qq11 qq1510 qq1511)
                                                                                have qq1513 := @Cash.Proof.aLeaf ℝ qq11 qq396 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1514 := @Cash.Proof.cLeaf ℝ qq11 qq396 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1515 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq396) qq1008 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq396) Cash.Proof.z qq1008 qq1514
                                                                                  (@Cash.Proof.azl ℝ qq11 qq1008)
                                                                                have qq1516 := Cash.L.sqLinked _ _ _ _ _ _ qq392 qq998 qq974 qq1513 qq1515
                                                                                have qq1517 := Cash.Proof.both _ _ _ _ _ _ _ qq1514 qq1005 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1518 := Cash.L.negD _ _ 4 qq1517 (Cash.L.packD _ _ qq1516)
                                                                                have qq1519 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                have qq1520 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1000) rfl
                                                                                have qq1521 := Cash.Proof.mulL _ _ _ _ _ _ qq1519 qq1520 (@Cash.Proof.aj ℝ _ qq397 _)
                                                                                have qq1522 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1521 qq1518
                                                                                have qq1523 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq397 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1000)) Cash.Proof.Kind.eq qq1522
                                                                                have qq1524 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 142856, 3184332799968902⟩) (⟨0, 142856, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                have qq1525 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 142856, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1000) rfl
                                                                                have qq1526 := Cash.Proof.mulL _ _ _ _ _ _ qq1524 qq1525 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1527 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1507 qq1512) (Cash.Proof.heqMul _ _ _ qq1523 qq1526)
                                                                                  (@Cash.Proof.both ℝ _ qq1510 qq1511 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq1510 _) (@Cash.Proof.aj ℝ _ qq1511 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1528 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq76
                                                                                have qq1529 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1530 := @Cash.Proof.cLeaf ℝ qq11 qq56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1531 := Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps
                                                                                let qq1532 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1531
                                                                                have qq1533 := Cash.Proof.left1 _ _ _ _ _ qq1530 (@Cash.Proof.azr ℝ qq11 qq1532)
                                                                                have qq1534 := Cash.L.sqLinked _ _ _ _ _ _ qq60 qq1528 qq330 qq1529 qq1533
                                                                                have qq1535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨292569088, 0, 3184332799968902⟩) (⟨292569088, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1531)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1536 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨292569088, 0, 3184332799968902⟩) (⟨0, 585138176, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                let qq1537 := Cash.Proof.leaf ⟨292569088, 0, 3184332799968902⟩ qq1531
                                                                                let qq1538 := Cash.Proof.leaf ⟨0, 585138176, 3184332799968902⟩ qq56
                                                                                have qq1539 := Cash.Proof.mulL _ _ _ _ _ _ qq1535 qq1536 (@Cash.Proof.aj ℝ qq11 qq1537 qq1538)
                                                                                have qq1540 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1534)) qq1539
                                                                                have qq1541 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq927
                                                                                have qq1542 := @Cash.Proof.aLeaf ℝ qq11 qq743 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1543 := @Cash.Proof.cLeaf ℝ qq11 qq743 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1544 := Cash.Proof.pre (Cash.L.Lg qq927) 1 Cash.Proof.eps
                                                                                let qq1545 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1544
                                                                                have qq1546 := Cash.Proof.left0 _ _ _ _ _ qq1543 (@Cash.Proof.azl ℝ qq11 qq1545)
                                                                                have qq1547 := Cash.L.sqLinked _ _ _ _ _ _ qq737 qq1541 qq954 qq1542 qq1546
                                                                                have qq1548 := @Cash.Proof.cLeaf ℝ qq11 qq1544 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1549 := Cash.Proof.both _ _ _ _ _ _ _ qq1543 qq1548 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1550 := Cash.L.negD _ _ 4 qq1549 (Cash.L.packD _ _ qq1547)
                                                                                have qq1551 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq743) rfl
                                                                                have qq1552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                let qq1553 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1544
                                                                                have qq1554 := Cash.Proof.mulL _ _ _ _ _ _ qq1551 qq1552 (@Cash.Proof.aj ℝ qq11 qq744 qq1553)
                                                                                have qq1555 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1554 qq1550
                                                                                have qq1556 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq744 qq1553) Cash.Proof.Kind.eq qq1555
                                                                                have qq1557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4571392, 3184332799968902⟩) (⟨0, 4571392, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq743) rfl
                                                                                have qq1558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4571392, 3184332799968902⟩) (⟨2285696, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                let qq1559 := Cash.Proof.leaf ⟨0, 4571392, 3184332799968902⟩ qq743
                                                                                let qq1560 := Cash.Proof.leaf ⟨2285696, 0, 3184332799968902⟩ qq1544
                                                                                have qq1561 := Cash.Proof.mulL _ _ _ _ _ _ qq1557 qq1558 (@Cash.Proof.aj ℝ qq11 qq1559 qq1560)
                                                                                have qq1562 := Cash.Proof.hadd _ _ _ _ _ qq1540 (Cash.Proof.heqMul _ _ _ qq1556 qq1561) (@Cash.Proof.right1 ℝ _ qq1559 qq1560 _ _ _
                                                                                  (@Cash.Proof.left0 ℝ _ qq1537 qq1538 qq1560 _ _ (@Cash.Proof.aj ℝ _ qq1537 qq1560) (@Cash.Proof.aj ℝ _ _ qq1538)) (@Cash.Proof.aj ℝ _ qq1559 _))
                                                                                let qq1564 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                  (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq170) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq873))
                                                                                have qq1565 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq179
                                                                                have qq1566 := @Cash.Proof.cLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1567 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1568 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq170) qq879 qq179 Cash.Proof.z qq879 qq1567 (@Cash.Proof.azl ℝ qq11 qq879)
                                                                                have qq1569 := Cash.Proof.both _ _ _ _ _ _ _ qq1566 qq1568 (@Cash.Proof.azl ℝ qq11 qq879)
                                                                                have qq1570 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq140 qq133 qq877 qq505 qq1565 qq1569
                                                                                have qq1571 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq131) rfl
                                                                                have qq1572 := @Cash.L.weaken ℝ _ qq132 1 3 rfl (Cash.L.refute _ _ qq188)
                                                                                have qq1573 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨4, 0, 0⟩) rfl) qq1571 qq1572
                                                                                have qq1574 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                have qq1575 := @Cash.Proof.cLeaf ℝ qq11 qq873 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                have qq1576 := Cash.Proof.both _ _ _ _ _ _ _ qq1574 qq1575 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1577 := Cash.Proof.both _ _ _ _ _ _ _ qq29 qq1576 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1578 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) qq23 rfl
                                                                                have qq1579 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                have qq1580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq873) rfl
                                                                                have qq1581 := Cash.Proof.mulL _ _ _ _ _ _ qq1579 qq1580 (@Cash.Proof.aj ℝ _ _ qq879)
                                                                                have qq1582 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                  (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq170) qq879)
                                                                                have qq1584 := fun (qq1563 : Cash.L.D qq1564 3) => have qq1583 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl)
                                                                                  (Cash.Proof.mulL _ _ _ _ _ _ qq1578 qq1581 qq1582) (Cash.L.negD _ _ _ qq1577 qq1563) :); (Cash.L.orClash _ _ _ _ qq1570 qq1573 qq1583 :)
                                                                                have qq1585 := @Cash.L.unpackD ℝ qq11 qq1564 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1584)
                                                                                have qq1586 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 12737331199875611⟩) (⟨17857, 0, 12737331199875611⟩) qq23 rfl
                                                                                have qq1587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨17857, 0, 12737331199875611⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                have qq1588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 12737331199875611⟩) (⟨0, 17857, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq873) rfl
                                                                                have qq1589 := Cash.Proof.mulL _ _ _ _ _ _ qq1587 qq1588 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq1590 := Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq170
                                                                                let qq1591 := Cash.Proof.leaf ⟨0, 17857, 25474662399751223⟩ qq873
                                                                                have qq1592 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq1590 qq1591)
                                                                                have qq1593 := Cash.Proof.heqMul _ _ _ qq1585 (Cash.Proof.mulL _ _ _ _ _ _ qq1586 qq1589 qq1592)
                                                                                have qq1594 := @Cash.Proof.ajs ℝ qq11 qq1559 (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1595 := Cash.Proof.node qq1537 qq1560
                                                                                let qq1596 := Cash.Proof.node qq1595 qq1590
                                                                                have qq1597 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1595 qq1590) (@Cash.Proof.aj ℝ qq11 qq1596 qq1591)
                                                                                let qq1598 := Cash.Proof.node qq1596 qq1591
                                                                                have qq1599 := Cash.Proof.left0 _ _ _ _ _ qq1597 (@Cash.Proof.aj ℝ qq11 qq1598 qq1538)
                                                                                have qq1600 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1559) (Cash.Proof.node qq1598 qq1538)
                                                                                have qq1601 := Cash.Proof.both _ _ _ _ _ _ _ qq1594 qq1599 qq1600
                                                                                have qq1602 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1562 qq1593 qq1601
                                                                                let qq1603 := Cash.Proof.leaf ⟨0, 142856, 3184332799968902⟩ qq396
                                                                                have qq1604 := @Cash.Proof.aj ℝ qq11 qq1603 (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1605 := Cash.Proof.node qq1603 (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1606 := Cash.Proof.right0 _ _ _ _ _ qq1604 (@Cash.Proof.aj ℝ qq11 qq1605 qq1559)
                                                                                let qq1607 := Cash.Proof.node qq1605 qq1559
                                                                                have qq1608 := Cash.Proof.left0 _ _ _ _ _ qq1606 (@Cash.Proof.aj ℝ qq11 qq1607 qq1510)
                                                                                let qq1609 := Cash.Proof.leaf ⟨71428, 0, 3184332799968902⟩ qq1000
                                                                                let qq1610 := Cash.Proof.node qq1511 qq1609
                                                                                let qq1611 := Cash.Proof.node qq1610 qq1596
                                                                                have qq1612 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1610 qq1596) (@Cash.Proof.aj ℝ qq11 qq1611 qq1591)
                                                                                let qq1613 := Cash.Proof.node qq1611 qq1591
                                                                                have qq1614 := Cash.Proof.right0 _ _ _ _ _ qq1612 (@Cash.Proof.aj ℝ qq11 qq1613 qq1538)
                                                                                have qq1615 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1607 qq1510) (Cash.Proof.node qq1613 qq1538)
                                                                                have qq1616 := Cash.Proof.both _ _ _ _ _ _ _ qq1608 qq1614 qq1615
                                                                                have qq1617 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1527 qq1602 qq1616
                                                                                let qq1619 := Cash.Proof.node qq655 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1369) qq227)
                                                                                have qq1620 := @Cash.Proof.cLeaf ℝ qq11 qq654 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                let qq1621 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1369
                                                                                have qq1622 := Cash.Proof.left1 _ _ _ _ _ qq632 (@Cash.Proof.azr ℝ qq11 qq1621)
                                                                                have qq1623 := Cash.Proof.both _ _ _ _ _ _ _ qq1620 qq1622 (@Cash.Proof.azl ℝ qq11 qq1621)
                                                                                have qq1624 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq650 qq117 qq1367 qq281 (@Cash.Proof.aj ℝ qq11 qq655 qq227) qq1623
                                                                                have qq1625 := @Cash.L.weaken ℝ _ qq89 1 3 rfl (Cash.L.refute _ _ qq283)
                                                                                have qq1626 := @Cash.Proof.cLeaf ℝ qq11 qq654 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1627 := @Cash.Proof.cLeaf ℝ qq11 qq1369 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1628 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1369) qq227 qq1621 (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq226) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1627 qq1308 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1629 := Cash.Proof.both _ _ _ _ _ _ _ qq1626 qq1628 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1631 := fun (qq1618 : Cash.L.D qq1619 3) => Cash.L.orClash _ _ _ _ qq1624 qq1625 (Cash.L.negD _ _ _ qq1629 qq1618)
                                                                                have qq1632 := @Cash.L.unpackD ℝ qq11 qq1619 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1631)
                                                                                have qq1633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 11428480000, 3184332799968902⟩) (⟨0, 11428480000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq654) rfl
                                                                                have qq1634 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 11428480000, 3184332799968902⟩) (⟨11428480000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1369) rfl
                                                                                have qq1635 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 11428480000, 3184332799968902⟩) (⟨0, 11428480000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                let qq1636 := Cash.Proof.leaf ⟨11428480000, 0, 3184332799968902⟩ qq1369
                                                                                let qq1637 := Cash.Proof.leaf ⟨0, 11428480000, 3184332799968902⟩ qq226
                                                                                have qq1638 := Cash.Proof.mulL _ _ _ _ _ _ qq1634 qq1635 (@Cash.Proof.aj ℝ qq11 qq1636 qq1637)
                                                                                let qq1639 := Cash.Proof.leaf ⟨0, 11428480000, 3184332799968902⟩ qq654
                                                                                have qq1640 := @Cash.Proof.aj ℝ qq11 qq1639 (Cash.Proof.node qq1636 qq1637)
                                                                                have qq1641 := Cash.Proof.heqMul _ _ _ qq1632 (Cash.Proof.mulL _ _ _ _ _ _ qq1633 qq1638 qq1640)
                                                                                let qq1645 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 8 Cash.Proof.eps)
                                                                                have qq1648 := fun (qq1646 : Cash.L.D qq1281 6) => Cash.L.Product.conflict _ _ _ qq480 _ _ _ (Cash.L.refute _ _ qq1034) (Cash.L.refute _ _ qq1034) qq1646 rfl
                                                                                have qq1650 := fun (qq1644 : Cash.L.D qq1645 6) => Cash.L.Product.conflict _ _ _ qq483 _ _ _ (Cash.L.refute _ _ qq1648) (Cash.L.refute _ _ qq1648) qq1644 rfl
                                                                                have qq1652 := fun (qq1643 : Cash.L.D qq523 6) => Cash.L.Product.conflict _ _ _ qq470 _ _ _ (Cash.L.refute _ _ qq1650) (Cash.L.refute _ _ qq1650) qq1643 rfl
                                                                                have qq1657 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq528) rfl
                                                                                have qq1658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq438) rfl
                                                                                have qq1659 := Cash.Proof.mulL _ _ _ _ _ _ qq1657 qq1658 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq1661 := Cash.Proof.node qq1639 qq1559
                                                                                have qq1662 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1559 qq1639) (@Cash.Proof.aj ℝ qq11 qq1605 qq1661)
                                                                                let qq1663 := Cash.Proof.leaf ⟨0, 17857, 25474662399751223⟩ qq528
                                                                                let qq1664 := Cash.Proof.node qq1605 qq1661
                                                                                let qq1665 := Cash.Proof.node qq1510 qq1663
                                                                                have qq1666 := Cash.Proof.both _ _ _ _ _ _ _ qq1662 (@Cash.Proof.aj ℝ qq11 qq1510 qq1663) (@Cash.Proof.aj ℝ qq11 qq1664 qq1665)
                                                                                let qq1667 := Cash.Proof.node qq1636 (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq438)
                                                                                let qq1668 := Cash.Proof.node qq1611 qq1667
                                                                                let qq1669 := Cash.Proof.node qq1591 qq1637
                                                                                have qq1670 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1611 qq1667) (@Cash.Proof.aj ℝ qq11 qq1591 qq1637) (@Cash.Proof.aj ℝ qq11 qq1668 qq1669)
                                                                                let qq1671 := Cash.Proof.node qq1668 qq1669
                                                                                have qq1672 := Cash.Proof.left0 _ _ _ _ _ qq1670 (@Cash.Proof.aj ℝ qq11 qq1671 qq1538)
                                                                                have qq1673 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1664 qq1665) (Cash.Proof.node qq1671 qq1538)
                                                                                have qq1674 := Cash.Proof.both _ _ _ _ _ _ _ qq1666 qq1672 qq1673
                                                                                have qq1676 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq74
                                                                                let qq1677 := Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps
                                                                                have qq1678 := @Cash.Proof.aLeaf ℝ qq11 qq1677 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1679 := @Cash.Proof.cLeaf ℝ qq11 qq1677 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1680 := @Cash.Proof.left1 ℝ _ qq64 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1677) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1677) Cash.Proof.z qq64 qq1679
                                                                                  (@Cash.Proof.azr ℝ qq11 qq64)
                                                                                have qq1681 := Cash.L.sqLinked _ _ _ _ _ _ qq1676 qq59 qq338 qq1678 qq1680
                                                                                have qq1682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨73142272, 0, 3184332799968902⟩) (⟨73142272, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq53) rfl
                                                                                have qq1683 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨73142272, 0, 3184332799968902⟩) (⟨0, 146284544, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1677)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1684 := Cash.Proof.leaf ⟨73142272, 0, 3184332799968902⟩ qq53
                                                                                let qq1685 := Cash.Proof.leaf ⟨0, 146284544, 3184332799968902⟩ qq1677
                                                                                have qq1686 := Cash.Proof.mulL _ _ _ _ _ _ qq1682 qq1683 (@Cash.Proof.aj ℝ qq11 qq1684 qq1685)
                                                                                have qq1687 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1681)) qq1686
                                                                                have qq1690 := fun (qq1688 : Cash.L.D qq173 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq133 qq144 qq146 qq186 _ _ _ _ (@Cash.L.topD ℝ qq11 qq132) qq149 qq167
                                                                                  (@Cash.L.posScaleD ℝ _ _ _ _ 2 (@Cash.Proof.hpos ℝ qq11 (⟨6, 0, 0⟩) rfl) qq181 (@Cash.L.negD ℝ _ qq173 _ 1 qq172 qq1688)) rfl
                                                                                have qq1691 := Cash.L.negD _ _ _ qq172 (Cash.L.refute _ _ qq1690)
                                                                                have qq1692 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 5⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 5⟩ qq170)) Cash.Proof.Kind.ge qq1691
                                                                                have qq1693 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨53571, 0, 124387⟩) (⟨17857, 0, 248775⟩) (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                have qq1694 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨53571, 0, 124387⟩) (⟨0, 53571, 124387⟩) qq23 rfl
                                                                                have qq1695 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨53571, 0, 124387⟩) (⟨0, 17857, 248775⟩) qq25 rfl
                                                                                have qq1696 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1697 := Cash.Proof.leaf ⟨17857, 0, 248775⟩ qq170
                                                                                have qq1698 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1697
                                                                                have qq1699 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1694 qq1695 qq1696) qq1693 qq1698
                                                                                have qq1700 := Cash.Proof.hmul _ _ _ _ _ qq1692 (@Cash.Proof.hpos ℝ qq11 (⟨53571, 0, 124387⟩) rfl) qq1699
                                                                                have qq1701 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1687 qq1700 (@Cash.Proof.right1 ℝ _ _ qq1697 _ _ _ (@Cash.Proof.left0 ℝ _ qq1684 qq1685 qq1697 _ _
                                                                                  (@Cash.Proof.ajs ℝ _ qq1684 qq1697) (@Cash.Proof.aj ℝ _ _ qq1685)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1704 := fun (qq1702 : Cash.L.D qq229 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq117 qq222 qq223 qq228 _ _ 5 _ (@Cash.L.topD ℝ qq11 qq116)
                                                                                  (Cash.L.refute _ _ qq208) qq221 qq1702 rfl
                                                                                have qq1705 := @Cash.L.unpackD ℝ qq11 qq229 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1704)
                                                                                have qq1706 := @Cash.Proof.hpos ℝ qq11 (⟨7142800000000, 0, 3184332799968902⟩) rfl
                                                                                have qq1707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7142800000000, 0, 3184332799968902⟩) (⟨7142800000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq1708 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7142800000000, 0, 3184332799968902⟩) (⟨0, 7142800000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq224) rfl
                                                                                have qq1709 := Cash.Proof.mulL _ _ _ _ _ _ qq1707 qq1708 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq1710 := Cash.Proof.leaf ⟨7142800000000, 0, 3184332799968902⟩ qq226
                                                                                let qq1711 := Cash.Proof.node qq1684 qq1710
                                                                                have qq1712 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1684 qq1710) (@Cash.Proof.aj ℝ qq11 qq1697 qq1711)
                                                                                let qq1713 := Cash.Proof.leaf ⟨0, 7142800000000, 3184332799968902⟩ qq224
                                                                                let qq1714 := Cash.Proof.node qq1697 qq1711
                                                                                let qq1715 := Cash.Proof.node qq1713 qq1685
                                                                                have qq1716 := Cash.Proof.both _ _ _ _ _ _ _ qq1712 (@Cash.Proof.ajs ℝ qq11 qq1685 qq1713) (@Cash.Proof.aj ℝ qq11 qq1714 qq1715)
                                                                                have qq1717 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq1714 qq1715)
                                                                                have qq1718 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1701 (Cash.Proof.hmul _ _ _ _ _ qq1705 qq1706 qq1709)
                                                                                  (Cash.Proof.left1 _ _ _ _ _ qq1716 qq1717)
                                                                                have qq1719 := @Cash.Proof.aLeaf ℝ qq11 qq50 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1720 := @Cash.Proof.cLeaf ℝ qq11 qq50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1721 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq50) qq1218 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq50) Cash.Proof.z qq1218 qq1720
                                                                                  (@Cash.Proof.azl ℝ qq11 qq1218)
                                                                                have qq1722 := Cash.L.sqLinked _ _ _ _ _ _ qq61 qq1217 qq936 qq1719 qq1721
                                                                                have qq1723 := @Cash.Proof.cLeaf ℝ qq11 qq1215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1724 := Cash.Proof.both _ _ _ _ _ _ _ qq1720 qq1723 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1725 := Cash.L.negD _ _ 4 qq1724 (Cash.L.packD _ _ qq1722)
                                                                                have qq1726 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq50) rfl
                                                                                have qq1727 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1215) rfl
                                                                                let qq1728 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1215
                                                                                have qq1729 := Cash.Proof.mulL _ _ _ _ _ _ qq1726 qq1727 (@Cash.Proof.aj ℝ qq11 qq51 qq1728)
                                                                                have qq1730 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1729 qq1725
                                                                                have qq1731 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq51 qq1728) Cash.Proof.Kind.eq qq1730
                                                                                have qq1732 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 73142272, 3184332799968902⟩) (⟨0, 73142272, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq50) rfl
                                                                                have qq1733 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 73142272, 3184332799968902⟩) (⟨36571136, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1215) rfl
                                                                                let qq1734 := Cash.Proof.leaf ⟨0, 73142272, 3184332799968902⟩ qq50
                                                                                let qq1735 := Cash.Proof.leaf ⟨36571136, 0, 3184332799968902⟩ qq1215
                                                                                have qq1736 := Cash.Proof.mulL _ _ _ _ _ _ qq1732 qq1733 (@Cash.Proof.aj ℝ qq11 qq1734 qq1735)
                                                                                have qq1737 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq923
                                                                                let qq1738 := Cash.Proof.pre (Cash.L.Lg qq923) 1 Cash.Proof.eps
                                                                                have qq1739 := @Cash.Proof.aLeaf ℝ qq11 qq1738 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1740 := @Cash.Proof.cLeaf ℝ qq11 qq1738 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1741 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq361)
                                                                                have qq1742 := Cash.L.sqLinked _ _ _ _ _ _ qq1737 qq356 qq966 qq1739 (Cash.Proof.left1 _ _ _ _ _ qq1740 qq1741)
                                                                                have qq1743 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨571424, 0, 3184332799968902⟩) (⟨571424, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq361) rfl
                                                                                have qq1744 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨571424, 0, 3184332799968902⟩) (⟨0, 1142848, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1738)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1745 := Cash.Proof.leaf ⟨571424, 0, 3184332799968902⟩ qq361
                                                                                let qq1746 := Cash.Proof.leaf ⟨0, 1142848, 3184332799968902⟩ qq1738
                                                                                have qq1747 := Cash.Proof.mulL _ _ _ _ _ _ qq1743 qq1744 (@Cash.Proof.aj ℝ qq11 qq1745 qq1746)
                                                                                have qq1748 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1742)) qq1747
                                                                                have qq1749 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1731 qq1736) qq1748 (@Cash.Proof.left1 ℝ _ qq1734 qq1735 _ _ _
                                                                                  (@Cash.Proof.right0 ℝ _ qq1745 qq1746 qq1735 _ _ (@Cash.Proof.aj ℝ _ qq1735 qq1745) (@Cash.Proof.aj ℝ _ _ qq1746)) (@Cash.Proof.aj ℝ _ qq1734 _))
                                                                                have qq1750 := @Cash.Proof.aLeaf ℝ qq11 qq380 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1751 := @Cash.Proof.cLeaf ℝ qq11 qq380 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1752 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq798)
                                                                                have qq1753 := Cash.L.sqLinked _ _ _ _ _ _ qq376 qq797 qq269 qq1750 (Cash.Proof.left0 _ _ _ _ _ qq1751 qq1752)
                                                                                have qq1754 := @Cash.Proof.cLeaf ℝ qq11 qq798 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1755 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq380) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq798) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq380) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq798) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1751 qq1754 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1756 := Cash.L.negD _ _ 4 qq1755 (Cash.L.packD _ _ qq1753)
                                                                                have qq1757 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq380) rfl
                                                                                have qq1758 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq798) rfl
                                                                                let qq1759 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq798
                                                                                have qq1760 := Cash.Proof.mulL _ _ _ _ _ _ qq1757 qq1758 (@Cash.Proof.aj ℝ qq11 qq381 qq1759)
                                                                                have qq1761 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1760 qq1756
                                                                                have qq1762 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq381 qq1759) Cash.Proof.Kind.eq qq1761
                                                                                have qq1763 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 91427840000, 3184332799968902⟩) (⟨0, 91427840000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq380) rfl
                                                                                have qq1764 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 91427840000, 3184332799968902⟩) (⟨45713920000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq798) rfl
                                                                                let qq1765 := Cash.Proof.leaf ⟨0, 91427840000, 3184332799968902⟩ qq380
                                                                                let qq1766 := Cash.Proof.leaf ⟨45713920000, 0, 3184332799968902⟩ qq798
                                                                                have qq1767 := Cash.Proof.mulL _ _ _ _ _ _ qq1763 qq1764 (@Cash.Proof.aj ℝ qq11 qq1765 qq1766)
                                                                                have qq1768 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1749 (Cash.Proof.heqMul _ _ _ qq1762 qq1767) (@Cash.Proof.both ℝ _ qq1734 _ qq1765 qq1766 _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1734 qq1765) (@Cash.Proof.left0 ℝ _ _ qq1746 qq1766 _ _ (@Cash.Proof.aj ℝ _ _ qq1766) (@Cash.Proof.aj ℝ _ _ qq1746))
                                                                                  (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1769 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq85
                                                                                have qq1770 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq83
                                                                                let qq1771 := Cash.Proof.pre (Cash.L.Lg qq85) 1 Cash.Proof.eps
                                                                                have qq1772 := @Cash.Proof.aLeaf ℝ qq11 qq1771 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1773 := @Cash.Proof.cLeaf ℝ qq11 qq1771 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1774 := Cash.Proof.pre (Cash.L.Lg qq83) 1 Cash.Proof.eps
                                                                                let qq1775 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1774
                                                                                have qq1776 := Cash.Proof.left1 _ _ _ _ _ qq1773 (@Cash.Proof.azr ℝ qq11 qq1775)
                                                                                have qq1777 := Cash.L.sqLinked _ _ _ _ _ _ qq1769 qq1770 qq293 qq1772 qq1776
                                                                                have qq1778 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1428560000, 0, 3184332799968902⟩) (⟨1428560000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1774)
                                                                                  (@Eq.refl Bool true)
                                                                                have qq1779 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1428560000, 0, 3184332799968902⟩) (⟨0, 2857120000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1771)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq1780 := Cash.Proof.leaf ⟨1428560000, 0, 3184332799968902⟩ qq1774
                                                                                let qq1781 := Cash.Proof.leaf ⟨0, 2857120000, 3184332799968902⟩ qq1771
                                                                                have qq1782 := Cash.Proof.mulL _ _ _ _ _ _ qq1778 qq1779 (@Cash.Proof.aj ℝ qq11 qq1780 qq1781)
                                                                                have qq1783 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1777)) qq1782
                                                                                have qq1784 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1768 qq1783 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ qq1746 qq1780 qq1781 _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ _ qq1780) (@Cash.Proof.aj ℝ _ qq1746 qq1781) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1785 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq126
                                                                                let qq1786 := Cash.Proof.pre (Cash.L.Lg qq126) 1 Cash.Proof.eps
                                                                                have qq1787 := @Cash.Proof.aLeaf ℝ qq11 qq1786 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1788 := @Cash.Proof.cLeaf ℝ qq11 qq1786 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1789 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq415)
                                                                                have qq1790 := Cash.L.sqLinked _ _ _ _ _ _ qq1785 qq413 qq198 qq1787 (Cash.Proof.left1 _ _ _ _ _ qq1788 qq1789)
                                                                                have qq1791 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨28571200000000, 0, 3184332799968902⟩) (⟨28571200000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq415) rfl
                                                                                have qq1792 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨28571200000000, 0, 3184332799968902⟩) (⟨0, 57142400000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1786) (@Eq.refl Bool true)
                                                                                let qq1793 := Cash.Proof.leaf ⟨28571200000000, 0, 3184332799968902⟩ qq415
                                                                                let qq1794 := Cash.Proof.leaf ⟨0, 57142400000000, 3184332799968902⟩ qq1786
                                                                                have qq1795 := Cash.Proof.mulL _ _ _ _ _ _ qq1791 qq1792 (@Cash.Proof.aj ℝ qq11 qq1793 qq1794)
                                                                                have qq1796 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1790)) qq1795
                                                                                have qq1797 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq925
                                                                                have qq1798 := @Cash.Proof.aLeaf ℝ qq11 qq1544 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1799 := @Cash.Proof.cLeaf ℝ qq11 qq1544 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1800 := Cash.Proof.pre (Cash.L.Lg qq925) 1 Cash.Proof.eps
                                                                                let qq1801 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1800
                                                                                have qq1802 := Cash.Proof.left0 _ _ _ _ _ qq1799 (@Cash.Proof.azl ℝ qq11 qq1801)
                                                                                have qq1803 := Cash.L.sqLinked _ _ _ _ _ _ qq1541 qq1797 qq958 qq1798 qq1802
                                                                                have qq1804 := @Cash.Proof.cLeaf ℝ qq11 qq1800 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1805 := Cash.Proof.both _ _ _ _ _ _ _ qq1799 qq1804 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1806 := Cash.L.negD _ _ 4 qq1805 (Cash.L.packD _ _ qq1803)
                                                                                have qq1807 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                have qq1808 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1800) rfl
                                                                                have qq1809 := Cash.Proof.mulL _ _ _ _ _ _ qq1807 qq1808 (@Cash.Proof.aj ℝ _ qq1545 _)
                                                                                have qq1810 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1809 qq1806
                                                                                have qq1811 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1545 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1800)) Cash.Proof.Kind.eq qq1810
                                                                                have qq1812 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2285696, 3184332799968902⟩) (⟨0, 2285696, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                have qq1813 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2285696, 3184332799968902⟩) (⟨1142848, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1800) rfl
                                                                                have qq1814 := Cash.Proof.mulL _ _ _ _ _ _ qq1812 qq1813 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1815 := Cash.Proof.hadd _ _ _ _ _ qq1796 (Cash.Proof.heqMul _ _ _ qq1811 qq1814) (@Cash.Proof.left0 ℝ _ qq1793 qq1794 _ _ _
                                                                                  (@Cash.Proof.right1 ℝ _ _ _ qq1793 _ _ (@Cash.Proof.aj ℝ _ qq1793 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq1794))
                                                                                let qq1816 := Cash.Proof.node (Cash.Proof.node qq1735 qq1745) qq1766
                                                                                let qq1817 := Cash.Proof.node qq1816 qq1780
                                                                                let qq1818 := Cash.Proof.node qq1793 (Cash.Proof.leaf ⟨1142848, 0, 3184332799968902⟩ qq1800)
                                                                                let qq1819 := Cash.Proof.leaf ⟨0, 2285696, 3184332799968902⟩ qq1544
                                                                                let qq1820 := Cash.Proof.node qq1817 qq1818
                                                                                have qq1821 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1817 qq1818) (@Cash.Proof.aj ℝ qq11 qq1819 qq1820)
                                                                                let qq1822 := Cash.Proof.node qq1746 qq1781
                                                                                let qq1823 := Cash.Proof.node qq1819 qq1820
                                                                                let qq1824 := Cash.Proof.node qq1794 qq1822
                                                                                have qq1825 := Cash.Proof.both _ _ _ _ _ _ _ qq1821 (@Cash.Proof.ajs ℝ qq11 qq1822 qq1794) (@Cash.Proof.aj ℝ qq11 qq1823 qq1824)
                                                                                let qq1826 := Cash.Proof.node qq1734 qq1765
                                                                                have qq1827 := @Cash.Proof.aj ℝ qq11 qq1826 (Cash.Proof.node qq1823 qq1824)
                                                                                have qq1828 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1784 qq1815 (Cash.Proof.left1 _ _ _ _ _ qq1825 qq1827)
                                                                                let qq1829 := Cash.Proof.node qq1819 qq1697
                                                                                let qq1830 := Cash.Proof.node qq1711 qq1820
                                                                                have qq1831 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1697 qq1819) (@Cash.Proof.aj ℝ qq11 qq1711 qq1820) (@Cash.Proof.aj ℝ qq11 qq1829 qq1830)
                                                                                let qq1832 := Cash.Proof.node qq1713 qq1794
                                                                                have qq1833 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1713 qq1794) (@Cash.Proof.aj ℝ qq11 qq1832 qq1822)
                                                                                let qq1834 := Cash.Proof.node qq1832 qq1822
                                                                                have qq1835 := Cash.Proof.left0 _ _ _ _ _ qq1833 (@Cash.Proof.aj ℝ qq11 qq1834 qq1685)
                                                                                let qq1836 := Cash.Proof.node qq1829 qq1830
                                                                                let qq1837 := Cash.Proof.node qq1834 qq1685
                                                                                have qq1838 := Cash.Proof.both _ _ _ _ _ _ _ qq1831 qq1835 (@Cash.Proof.aj ℝ qq11 qq1836 qq1837)
                                                                                have qq1839 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1826
                                                                                let qq1840 := Cash.Proof.node qq1826 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1841 := @Cash.Proof.aj ℝ qq11 qq1840 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1842 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1840 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq1836 qq1837)
                                                                                have qq1843 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1839 qq1841) qq1838 qq1842
                                                                                have qq1844 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1718 qq1828 qq1843
                                                                                have qq1845 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 12737331199875611⟩)
                                                                                  (⟨0, 53571, 124387⟩) (⟨0, 1371417599982143, 3184332799968902⟩) rfl
                                                                                have qq1846 := @Cash.Proof.aj ℝ qq11 qq1603 (Cash.Proof.leaf ⟨0, 1371417599982143, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1847 := Cash.Proof.node qq1603 (Cash.Proof.leaf ⟨0, 1371417599982143, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1848 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1845 qq1846) (@Cash.Proof.aj ℝ qq11 qq1847 qq1661)
                                                                                let qq1849 := Cash.Proof.node qq1847 qq1661
                                                                                have qq1850 := Cash.Proof.right1 _ _ _ _ _ qq1848 (@Cash.Proof.aj ℝ qq11 qq1826 qq1849)
                                                                                have qq1851 := @Cash.Proof.aj ℝ qq11 qq1663 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq1852 := Cash.Proof.node qq1663 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq1853 := Cash.Proof.left1 _ _ _ _ _ qq1851 (@Cash.Proof.aj ℝ qq11 qq1510 qq1852)
                                                                                have qq1854 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1826 qq1849) (Cash.Proof.node qq1510 qq1852)
                                                                                have qq1855 := Cash.Proof.both _ _ _ _ _ _ _ qq1850 qq1853 qq1854
                                                                                have qq1856 := @Cash.Proof.cLeaf ℝ qq11 qq1544 (⟨2285696, 0, 3184332799968902⟩) (⟨0, 2285696, 3184332799968902⟩) rfl
                                                                                have qq1857 := @Cash.Proof.left1 ℝ _ qq1537 qq1560 qq1819 Cash.Proof.z qq1537 qq1856 (@Cash.Proof.azr ℝ qq11 qq1537)
                                                                                have qq1858 := @Cash.Proof.aLeaf ℝ qq11 qq170 (⟨17857, 0, 25474662399751223⟩) (⟨17857, 0, 248775⟩) (⟨228569600000000, 0, 3184332799968902⟩) rfl
                                                                                let qq1859 := Cash.Proof.leaf ⟨228569600000000, 0, 3184332799968902⟩ qq170
                                                                                have qq1860 := Cash.Proof.both _ _ _ _ _ _ _ qq1857 qq1858 (@Cash.Proof.aj ℝ qq11 qq1537 qq1859)
                                                                                let qq1861 := Cash.Proof.node qq1537 qq1859
                                                                                have qq1862 := Cash.Proof.left1 _ _ _ _ _ qq1860 (@Cash.Proof.aj ℝ qq11 qq1610 qq1861)
                                                                                let qq1863 := Cash.Proof.node qq1610 qq1861
                                                                                have qq1864 := Cash.Proof.left0 _ _ _ _ _ qq1862 (@Cash.Proof.aj ℝ qq11 qq1863 qq1667)
                                                                                have qq1865 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 11428480000, 3184332799968902⟩) (⟨7142800000000, 0, 3184332799968902⟩)
                                                                                  (⟨2377123840000, 0, 1061444266656300⟩) rfl
                                                                                let qq1866 := Cash.Proof.node qq1684 qq1591
                                                                                let qq1867 := Cash.Proof.leaf ⟨2377123840000, 0, 1061444266656300⟩ qq226
                                                                                have qq1868 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1591 qq1684) qq1865 (@Cash.Proof.aj ℝ qq11 qq1866 qq1867)
                                                                                let qq1869 := Cash.Proof.node qq1866 qq1867
                                                                                have qq1870 := Cash.Proof.right0 _ _ _ _ _ qq1868 (@Cash.Proof.aj ℝ qq11 qq1869 qq1820)
                                                                                let qq1871 := Cash.Proof.node qq1863 qq1667
                                                                                let qq1872 := Cash.Proof.node qq1869 qq1820
                                                                                have qq1873 := Cash.Proof.both _ _ _ _ _ _ _ qq1864 qq1870 (@Cash.Proof.aj ℝ qq11 qq1871 qq1872)
                                                                                let qq1874 := Cash.Proof.node qq1538 qq1822
                                                                                have qq1875 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1538 qq1822) (@Cash.Proof.aj ℝ qq11 qq1832 qq1874)
                                                                                let qq1876 := Cash.Proof.node qq1832 qq1874
                                                                                have qq1877 := Cash.Proof.right0 _ _ _ _ _ qq1875 (@Cash.Proof.aj ℝ qq11 qq1876 qq1685)
                                                                                have qq1878 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1871 qq1872) (Cash.Proof.node qq1876 qq1685)
                                                                                have qq1879 := Cash.Proof.both _ _ _ _ _ _ _ qq1873 qq1877 qq1878
                                                                                have qq1880 := Cash.Proof.both _ _ _ _ _ _ _ qq1855 qq1879 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1882 := @Cash.Proof.aLeaf ℝ qq11 qq418 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1883 := @Cash.Proof.cLeaf ℝ qq11 qq418 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1884 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq224)
                                                                                have qq1885 := Cash.L.sqLinked _ _ _ _ _ _ qq414 qq222 qq206 qq1882 (Cash.Proof.left0 _ _ _ _ _ qq1883 qq1884)
                                                                                have qq1886 := @Cash.Proof.cLeaf ℝ qq11 qq224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1887 := Cash.Proof.both _ _ _ _ _ _ _ qq1883 qq1886 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1888 := Cash.L.negD _ _ 4 qq1887 (Cash.L.packD _ _ qq1885)
                                                                                have qq1889 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq418) rfl
                                                                                have qq1890 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq224) rfl
                                                                                let qq1891 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq224
                                                                                have qq1892 := Cash.Proof.mulL _ _ _ _ _ _ qq1889 qq1890 (@Cash.Proof.aj ℝ qq11 qq419 qq1891)
                                                                                have qq1893 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1892 qq1888
                                                                                have qq1894 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq419 qq1891) Cash.Proof.Kind.eq qq1893
                                                                                have qq1895 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14285600000000, 3184332799968902⟩) (⟨0, 14285600000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq418) rfl
                                                                                have qq1896 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 14285600000000, 3184332799968902⟩) (⟨7142800000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq224) rfl
                                                                                let qq1897 := Cash.Proof.leaf ⟨0, 14285600000000, 3184332799968902⟩ qq418
                                                                                let qq1898 := Cash.Proof.leaf ⟨7142800000000, 0, 3184332799968902⟩ qq224
                                                                                have qq1899 := Cash.Proof.mulL _ _ _ _ _ _ qq1895 qq1896 (@Cash.Proof.aj ℝ qq11 qq1897 qq1898)
                                                                                have qq1900 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq1645
                                                                                have qq1901 := @Cash.Proof.aLeaf ℝ qq11 qq1284 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1902 := @Cash.Proof.cLeaf ℝ qq11 qq1284 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                let qq1903 := Cash.Proof.pre (Cash.L.Lg qq1645) 1 Cash.Proof.eps
                                                                                have qq1904 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1903)
                                                                                have qq1905 := Cash.L.sqLinked _ _ _ _ _ _ qq1282 qq1900 qq483 qq1901 (Cash.Proof.left0 _ _ _ _ _ qq1902 qq1904)
                                                                                have qq1906 := @Cash.Proof.cLeaf ℝ qq11 qq1903 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1907 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1284) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1903) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1284) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1903) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1902 qq1906 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1908 := Cash.L.negD _ _ 4 qq1907 (Cash.L.packD _ _ qq1905)
                                                                                have qq1909 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq1910 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1903) (@Eq.refl Bool true)
                                                                                let qq1911 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1903
                                                                                have qq1912 := Cash.Proof.mulL _ _ _ _ _ _ qq1909 qq1910 (@Cash.Proof.aj ℝ qq11 qq1285 qq1911)
                                                                                have qq1913 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1912 qq1908
                                                                                have qq1914 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1285 qq1911) Cash.Proof.Kind.eq qq1913
                                                                                have qq1915 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 6368665599937805⟩) (⟨0, 17857, 6368665599937805⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq1916 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 6368665599937805⟩) (⟨17857, 0, 12737331199875611⟩) (@Cash.Proof.epsR ℝ qq11 qq1903) rfl
                                                                                let qq1917 := Cash.Proof.leaf ⟨0, 17857, 6368665599937805⟩ qq1284
                                                                                have qq1918 := @Cash.Proof.aj ℝ qq11 qq1917 (Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ qq1903)
                                                                                have qq1919 := Cash.Proof.heqMul _ _ _ qq1914 (Cash.Proof.mulL _ _ _ _ _ _ qq1915 qq1916 qq1918)
                                                                                have qq1920 := @Cash.Proof.aLeaf ℝ qq11 qq1252 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1921 := @Cash.Proof.cLeaf ℝ qq11 qq1252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1922 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1786)
                                                                                have qq1923 := Cash.L.sqLinked _ _ _ _ _ _ qq1249 qq1785 qq194 qq1920 (Cash.Proof.left0 _ _ _ _ _ qq1921 qq1922)
                                                                                have qq1924 := @Cash.Proof.cLeaf ℝ qq11 qq1786 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1925 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1252) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1786) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1252) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1786) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1921 qq1924 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1926 := Cash.L.negD _ _ 4 qq1925 (Cash.L.packD _ _ qq1923)
                                                                                have qq1927 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1252) rfl
                                                                                have qq1928 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1786) rfl
                                                                                let qq1929 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1786
                                                                                have qq1930 := Cash.Proof.mulL _ _ _ _ _ _ qq1927 qq1928 (@Cash.Proof.aj ℝ qq11 qq1253 qq1929)
                                                                                have qq1931 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq1930 qq1926
                                                                                have qq1932 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1253 qq1929) Cash.Proof.Kind.eq qq1931
                                                                                have qq1933 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 114284800000000, 3184332799968902⟩) (⟨0, 114284800000000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1252) rfl
                                                                                have qq1934 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 114284800000000, 3184332799968902⟩) (⟨57142400000000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq1786) rfl
                                                                                let qq1935 := Cash.Proof.leaf ⟨0, 114284800000000, 3184332799968902⟩ qq1252
                                                                                let qq1936 := Cash.Proof.leaf ⟨57142400000000, 0, 3184332799968902⟩ qq1786
                                                                                have qq1937 := Cash.Proof.mulL _ _ _ _ _ _ qq1933 qq1934 (@Cash.Proof.aj ℝ qq11 qq1935 qq1936)
                                                                                have qq1938 := @Cash.Proof.aLeaf ℝ qq11 qq1903 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1939 := @Cash.Proof.cLeaf ℝ qq11 qq1903 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1940 := @Cash.Proof.left1 ℝ _ qq535 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1903) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1903) Cash.Proof.z qq535 qq1939
                                                                                  (@Cash.Proof.azr ℝ qq11 qq535)
                                                                                have qq1941 := Cash.L.sqLinked _ _ _ _ _ _ qq1900 qq524 qq470 qq1938 qq1940
                                                                                have qq1942 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq528) rfl
                                                                                have qq1943 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 12737331199875611⟩) (@Cash.Proof.epsR ℝ qq11 qq1903) rfl
                                                                                let qq1944 := Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ qq528
                                                                                have qq1945 := @Cash.Proof.aj ℝ qq11 qq1944 (Cash.Proof.leaf ⟨0, 17857, 12737331199875611⟩ qq1903)
                                                                                have qq1946 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1941)) (Cash.Proof.mulL _ _ _ _ _ _ qq1942 qq1943 qq1945)
                                                                                have qq1947 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1932 qq1937) qq1946 (@Cash.Proof.both ℝ _ qq1935 qq1936 qq1944 _ _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1935 qq1944) (@Cash.Proof.aj ℝ _ qq1936 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1948 := @Cash.Proof.cLeaf ℝ qq11 qq1903 (⟨17857, 0, 12737331199875611⟩) (⟨0, 17857, 12737331199875611⟩) rfl
                                                                                have qq1949 := @Cash.Proof.right1 ℝ _ qq1936 (Cash.Proof.leaf ⟨0, 17857, 12737331199875611⟩ qq1903) (Cash.Proof.leaf
                                                                                  ⟨17857, 0, 12737331199875611⟩ qq1903) Cash.Proof.z qq1936 qq1948 (@Cash.Proof.azr ℝ qq11 qq1936)
                                                                                have qq1950 := Cash.Proof.left1 _ _ _ _ _ qq1949 (@Cash.Proof.aj ℝ qq11 qq1917 qq1936)
                                                                                let qq1951 := Cash.Proof.node qq1917 qq1936
                                                                                have qq1952 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1935 qq1944) qq1951
                                                                                have qq1953 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1919 qq1947 (Cash.Proof.right1 _ _ _ _ _ qq1950 qq1952)
                                                                                have qq1954 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1894 qq1899) qq1953 (@Cash.Proof.both ℝ _ qq1897 qq1898 _ qq1951 _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1897 _) (@Cash.Proof.aj ℝ _ qq1898 qq1951) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq1957 := fun (qq1955 : Cash.L.D qq326 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq60 qq321 qq322 qq325 _ _ 5 _ (@Cash.L.topD ℝ qq11 qq55)
                                                                                  (Cash.L.refute _ _ qq299) qq320 qq1955 rfl
                                                                                have qq1958 := @Cash.L.unpackD ℝ qq11 qq326 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1957)
                                                                                have qq1959 := @Cash.Proof.hpos ℝ qq11 (⟨714280000, 0, 3184332799968902⟩) rfl
                                                                                have qq1960 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨714280000, 0, 3184332799968902⟩) (⟨714280000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq1961 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨714280000, 0, 3184332799968902⟩) (⟨0, 714280000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq323) rfl
                                                                                have qq1962 := Cash.Proof.mulL _ _ _ _ _ _ qq1960 qq1961 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq1965 := fun (qq1963 : Cash.L.D qq1025 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq915 qq1016 qq1018 qq1021 _ _ 6 1 (Cash.L.refute _ _ qq1013)
                                                                                  (@Cash.L.topD ℝ _ _) qq1015 (@Cash.L.negD ℝ _ qq1025 _ 2 qq1024 qq1963) rfl
                                                                                have qq1966 := @Cash.L.unpackD ℝ qq11 qq1025 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1965)
                                                                                have qq1967 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨71428, 0, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1019) rfl
                                                                                have qq1968 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨71428, 0, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1002) rfl
                                                                                let qq1969 := Cash.Proof.leaf ⟨71428, 0, 3184332799968902⟩ qq1019
                                                                                let qq1970 := Cash.Proof.leaf ⟨0, 71428, 3184332799968902⟩ qq1002
                                                                                have qq1971 := Cash.Proof.mulL _ _ _ _ _ _ qq1967 qq1968 (@Cash.Proof.aj ℝ qq11 qq1969 qq1970)
                                                                                have qq1972 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1958 qq1959 qq1962)
                                                                                  (Cash.Proof.hmul _ _ _ _ _ qq1966 qq1067 qq1971) (@Cash.Proof.right1 ℝ _ qq1969 qq1970 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq1970 _ _
                                                                                  (@Cash.Proof.aj ℝ _ _ qq1970) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq1969 _))
                                                                                let qq1974 := Cash.Proof.node qq1801 (Cash.Proof.node qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1738))
                                                                                have qq1975 := @Cash.Proof.cLeaf ℝ qq11 qq1800 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1976 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1738)
                                                                                have qq1977 := Cash.Proof.both _ _ _ _ _ _ _ qq1975 (Cash.Proof.left0 _ _ _ _ _ qq67 qq1976) qq1976
                                                                                have qq1978 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1797 qq60 qq1737 qq962 (@Cash.Proof.aj ℝ qq11 qq1801 qq65) qq1977
                                                                                have qq1979 := @Cash.L.weaken ℝ _ qq923 1 3 rfl (Cash.L.refute _ _ qq964)
                                                                                have qq1980 := @Cash.Proof.cLeaf ℝ qq11 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq1981 := @Cash.Proof.cLeaf ℝ qq11 qq1738 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq1982 := @Cash.Proof.both ℝ _ qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1738) qq57 (Cash.Proof.leaf
                                                                                  ⟨1, 0, 0⟩ qq1738) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1980 qq1981 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1983 := Cash.Proof.both _ _ _ _ _ _ _ qq1804 qq1982 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq1985 := fun (qq1973 : Cash.L.D qq1974 3) => Cash.L.orClash _ _ _ _ qq1978 qq1979 (Cash.L.negD _ _ _ qq1983 qq1973)
                                                                                have qq1986 := @Cash.L.unpackD ℝ qq11 qq1974 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1985)
                                                                                have qq1987 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1142848, 3184332799968902⟩) (⟨0, 1142848, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1800) rfl
                                                                                have qq1988 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1142848, 3184332799968902⟩) (⟨0, 1142848, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq1989 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1142848, 3184332799968902⟩) (⟨1142848, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1738) rfl
                                                                                let qq1990 := Cash.Proof.leaf ⟨0, 1142848, 3184332799968902⟩ qq56
                                                                                let qq1991 := Cash.Proof.leaf ⟨1142848, 0, 3184332799968902⟩ qq1738
                                                                                have qq1992 := Cash.Proof.mulL _ _ _ _ _ _ qq1988 qq1989 (@Cash.Proof.aj ℝ qq11 qq1990 qq1991)
                                                                                let qq1993 := Cash.Proof.leaf ⟨0, 1142848, 3184332799968902⟩ qq1800
                                                                                have qq1994 := @Cash.Proof.aj ℝ qq11 qq1993 (Cash.Proof.node qq1990 qq1991)
                                                                                have qq1995 := Cash.Proof.heqMul _ _ _ qq1986 (Cash.Proof.mulL _ _ _ _ _ _ qq1987 qq1992 qq1994)
                                                                                have qq1996 := @Cash.Proof.aLeaf ℝ qq11 qq1372 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1997 := @Cash.Proof.cLeaf ℝ qq11 qq1372 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq1998 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1771)
                                                                                have qq1999 := Cash.L.sqLinked _ _ _ _ _ _ qq1368 qq1769 qq289 qq1996 (Cash.Proof.left0 _ _ _ _ _ qq1997 qq1998)
                                                                                have qq2000 := @Cash.Proof.cLeaf ℝ qq11 qq1771 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2001 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1372) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1771) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1372) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1771) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1997 qq2000 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2002 := Cash.L.negD _ _ 4 qq2001 (Cash.L.packD _ _ qq1999)
                                                                                have qq2003 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1372) rfl
                                                                                have qq2004 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1771) rfl
                                                                                let qq2005 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1771
                                                                                have qq2006 := Cash.Proof.mulL _ _ _ _ _ _ qq2003 qq2004 (@Cash.Proof.aj ℝ qq11 qq1373 qq2005)
                                                                                have qq2007 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq2006 qq2002
                                                                                have qq2008 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1373 qq2005) Cash.Proof.Kind.eq qq2007
                                                                                have qq2009 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5714240000, 3184332799968902⟩) (⟨0, 5714240000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1372) rfl
                                                                                have qq2010 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5714240000, 3184332799968902⟩) (⟨2857120000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1771) rfl
                                                                                let qq2011 := Cash.Proof.leaf ⟨0, 5714240000, 3184332799968902⟩ qq1372
                                                                                let qq2012 := Cash.Proof.leaf ⟨2857120000, 0, 3184332799968902⟩ qq1771
                                                                                have qq2013 := Cash.Proof.mulL _ _ _ _ _ _ qq2009 qq2010 (@Cash.Proof.aj ℝ qq11 qq2011 qq2012)
                                                                                let qq2014 := Cash.Proof.node qq1991 qq2012
                                                                                have qq2015 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1991 qq2012) (@Cash.Proof.aj ℝ qq11 qq1990 qq2014)
                                                                                let qq2016 := Cash.Proof.node qq1990 qq2014
                                                                                have qq2017 := Cash.Proof.left1 _ _ _ _ _ qq2015 (@Cash.Proof.aj ℝ qq11 qq1993 qq2016)
                                                                                have qq2018 := @Cash.Proof.aj ℝ qq11 qq2011 (Cash.Proof.node qq1993 qq2016)
                                                                                have qq2019 := Cash.Proof.hadd _ _ _ _ _ qq1995 (Cash.Proof.heqMul _ _ _ qq2008 qq2013) (Cash.Proof.right1 _ _ _ _ _ qq2017 qq2018)
                                                                                have qq2020 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨714280000, 0, 3184332799968902⟩) (⟨0, 1142848, 3184332799968902⟩) (⟨237712384, 0, 1061444266656300⟩) rfl
                                                                                let qq2021 := Cash.Proof.leaf ⟨237712384, 0, 1061444266656300⟩ qq56
                                                                                have qq2022 := Cash.Proof.left0 _ _ _ _ _ qq2020 (@Cash.Proof.aj ℝ qq11 qq2021 qq1970)
                                                                                let qq2023 := Cash.Proof.node qq2021 qq1970
                                                                                have qq2024 := Cash.Proof.right0 _ _ _ _ _ qq2022 (@Cash.Proof.aj ℝ qq11 qq2023 qq2014)
                                                                                let qq2025 := Cash.Proof.node qq2023 qq2014
                                                                                let qq2026 := Cash.Proof.leaf ⟨0, 714280000, 3184332799968902⟩ qq323
                                                                                have qq2027 := Cash.Proof.left0 _ _ _ _ _ qq2024 (@Cash.Proof.aj ℝ qq11 qq2025 qq2026)
                                                                                let qq2028 := Cash.Proof.node qq1969 qq1993
                                                                                let qq2029 := Cash.Proof.node qq2025 qq2026
                                                                                have qq2030 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1969 qq1993) qq2027 (@Cash.Proof.aj ℝ qq11 qq2028 qq2029)
                                                                                have qq2031 := @Cash.Proof.aj ℝ qq11 qq2011 (Cash.Proof.node qq2028 qq2029)
                                                                                have qq2032 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1972 qq2019 (Cash.Proof.right1 _ _ _ _ _ qq2030 qq2031)
                                                                                let qq2033 := Cash.Proof.node qq1944 qq2011
                                                                                have qq2034 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1944 qq2011) (@Cash.Proof.aj ℝ qq11 qq1935 qq2033)
                                                                                let qq2035 := Cash.Proof.node qq1935 qq2033
                                                                                have qq2036 := Cash.Proof.left1 _ _ _ _ _ qq2034 (@Cash.Proof.aj ℝ qq11 qq1897 qq2035)
                                                                                let qq2037 := Cash.Proof.node qq1898 qq1951
                                                                                let qq2038 := Cash.Proof.node qq2037 qq2025
                                                                                have qq2039 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2037 qq2025) (@Cash.Proof.aj ℝ qq11 qq2038 qq2026)
                                                                                let qq2040 := Cash.Proof.node qq2038 qq2026
                                                                                have qq2041 := Cash.Proof.right1 _ _ _ _ _ qq2039 (@Cash.Proof.aj ℝ qq11 qq2028 qq2040)
                                                                                have qq2042 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1897 qq2035) (Cash.Proof.node qq2028 qq2040)
                                                                                have qq2043 := Cash.Proof.both _ _ _ _ _ _ _ qq2036 qq2041 qq2042
                                                                                have qq2044 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1954 qq2032 qq2043
                                                                                have qq2045 := @Cash.Proof.aLeaf ℝ qq11 qq1075 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2046 := @Cash.Proof.cLeaf ℝ qq11 qq1075 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2047 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1075) qq880 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1075) Cash.Proof.z qq880 qq2046
                                                                                  (@Cash.Proof.azl ℝ qq11 qq880)
                                                                                have qq2048 := Cash.L.sqLinked _ _ _ _ _ _ qq1072 qq878 qq503 qq2045 qq2047
                                                                                have qq2049 := @Cash.Proof.cLeaf ℝ qq11 qq875 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2050 := Cash.Proof.both _ _ _ _ _ _ _ qq2046 qq2049 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2051 := Cash.L.negD _ _ 4 qq2050 (Cash.L.packD _ _ qq2048)
                                                                                have qq2052 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1075) rfl
                                                                                have qq2053 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq875) rfl
                                                                                have qq2054 := Cash.Proof.mulL _ _ _ _ _ _ qq2052 qq2053 (@Cash.Proof.aj ℝ _ qq1076 _)
                                                                                have qq2055 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq2054 qq2051
                                                                                have qq2056 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1076 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq875)) Cash.Proof.Kind.eq qq2055
                                                                                have qq2057 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 12737331199875611⟩) (⟨17857, 0, 12737331199875611⟩) (@Cash.Proof.epsR ℝ qq11 qq1075) rfl
                                                                                have qq2058 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 12737331199875611⟩) (⟨0, 17857, 25474662399751223⟩) (@Cash.Proof.epsR ℝ qq11 qq875) rfl
                                                                                have qq2059 := Cash.Proof.mulL _ _ _ _ _ _ qq2057 qq2058 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2060 := @Cash.Proof.aLeaf ℝ qq11 qq1531 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2061 := @Cash.Proof.cLeaf ℝ qq11 qq1531 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2062 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1677)
                                                                                have qq2063 := Cash.L.sqLinked _ _ _ _ _ _ qq1528 qq1676 qq334 qq2060 (Cash.Proof.left0 _ _ _ _ _ qq2061 qq2062)
                                                                                have qq2064 := @Cash.Proof.cLeaf ℝ qq11 qq1677 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2065 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1531) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1677) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1531) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq1677) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2061 qq2064 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2066 := Cash.L.negD _ _ 4 qq2065 (Cash.L.packD _ _ qq2063)
                                                                                have qq2067 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1531) rfl
                                                                                have qq2068 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq1677) rfl
                                                                                let qq2069 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1677
                                                                                have qq2070 := Cash.Proof.mulL _ _ _ _ _ _ qq2067 qq2068 (@Cash.Proof.aj ℝ qq11 qq1532 qq2069)
                                                                                have qq2071 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq2070 qq2066
                                                                                have qq2072 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1532 qq2069) Cash.Proof.Kind.eq qq2071
                                                                                have qq2073 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 292569088, 3184332799968902⟩) (⟨0, 292569088, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1531) rfl
                                                                                have qq2074 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 292569088, 3184332799968902⟩) (⟨146284544, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1677) rfl
                                                                                let qq2075 := Cash.Proof.leaf ⟨0, 292569088, 3184332799968902⟩ qq1531
                                                                                let qq2076 := Cash.Proof.leaf ⟨146284544, 0, 3184332799968902⟩ qq1677
                                                                                have qq2077 := Cash.Proof.mulL _ _ _ _ _ _ qq2073 qq2074 (@Cash.Proof.aj ℝ qq11 qq2075 qq2076)
                                                                                have qq2078 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2056 qq2059) (Cash.Proof.heqMul _ _ _ qq2072 qq2077) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                                  (@Cash.Proof.right1 ℝ _ qq2075 qq2076 _ _ _ (@Cash.Proof.aj ℝ _ _ qq2076) (@Cash.Proof.aj ℝ _ qq2075 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq2079 := @Cash.Proof.aLeaf ℝ qq11 qq1774 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2080 := @Cash.Proof.cLeaf ℝ qq11 qq1774 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2081 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq323)
                                                                                have qq2082 := Cash.L.sqLinked _ _ _ _ _ _ qq1770 qq321 qq297 qq2079 (Cash.Proof.left0 _ _ _ _ _ qq2080 qq2081)
                                                                                have qq2083 := @Cash.Proof.cLeaf ℝ qq11 qq323 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2084 := Cash.Proof.both _ _ _ _ _ _ _ qq2080 qq2083 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2085 := Cash.L.negD _ _ 4 qq2084 (Cash.L.packD _ _ qq2082)
                                                                                have qq2086 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq1774) rfl
                                                                                have qq2087 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq323) rfl
                                                                                let qq2088 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq323
                                                                                have qq2089 := Cash.Proof.mulL _ _ _ _ _ _ qq2086 qq2087 (@Cash.Proof.aj ℝ qq11 qq1775 qq2088)
                                                                                have qq2090 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq2089 qq2085
                                                                                have qq2091 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq1775 qq2088) Cash.Proof.Kind.eq qq2090
                                                                                have qq2092 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1428560000, 3184332799968902⟩) (⟨0, 1428560000, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq1774) rfl
                                                                                have qq2093 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1428560000, 3184332799968902⟩) (⟨714280000, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq323) rfl
                                                                                let qq2094 := Cash.Proof.leaf ⟨0, 1428560000, 3184332799968902⟩ qq1774
                                                                                let qq2095 := Cash.Proof.leaf ⟨714280000, 0, 3184332799968902⟩ qq323
                                                                                have qq2096 := Cash.Proof.mulL _ _ _ _ _ _ qq2092 qq2093 (@Cash.Proof.aj ℝ qq11 qq2094 qq2095)
                                                                                let qq2098 := Cash.Proof.node qq680 (Cash.Proof.node qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq860))
                                                                                have qq2099 := @Cash.Proof.cLeaf ℝ qq11 qq679 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2100 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq860)
                                                                                have qq2101 := Cash.Proof.both _ _ _ _ _ _ _ qq2099 (Cash.Proof.left0 _ _ _ _ _ qq67 qq2100) qq2100
                                                                                have qq2102 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq673 qq60 qq857 qq946 (@Cash.Proof.aj ℝ qq11 qq680 qq65) qq2101
                                                                                have qq2103 := @Cash.L.weaken ℝ _ qq856 1 3 rfl (Cash.L.refute _ _ qq948)
                                                                                have qq2104 := @Cash.Proof.cLeaf ℝ qq11 qq679 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2105 := @Cash.Proof.cLeaf ℝ qq11 qq860 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2106 := @Cash.Proof.both ℝ _ qq65 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq860) qq57 (Cash.Proof.leaf
                                                                                  ⟨1, 0, 0⟩ qq860) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1980 qq2105 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2107 := Cash.Proof.both _ _ _ _ _ _ _ qq2104 qq2106 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2109 := fun (qq2097 : Cash.L.D qq2098 3) => Cash.L.orClash _ _ _ _ qq2102 qq2103 (Cash.L.negD _ _ _ qq2107 qq2097)
                                                                                have qq2110 := @Cash.L.unpackD ℝ qq11 qq2098 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2109)
                                                                                have qq2111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 18285568, 3184332799968902⟩) (⟨0, 18285568, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq679) rfl
                                                                                have qq2112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 18285568, 3184332799968902⟩) (⟨0, 18285568, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq2113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 18285568, 3184332799968902⟩) (⟨18285568, 0, 3184332799968902⟩) (@Cash.Proof.epsR ℝ qq11 qq860) rfl
                                                                                let qq2114 := Cash.Proof.leaf ⟨0, 18285568, 3184332799968902⟩ qq56
                                                                                let qq2115 := Cash.Proof.leaf ⟨18285568, 0, 3184332799968902⟩ qq860
                                                                                have qq2116 := Cash.Proof.mulL _ _ _ _ _ _ qq2112 qq2113 (@Cash.Proof.aj ℝ qq11 qq2114 qq2115)
                                                                                let qq2117 := Cash.Proof.leaf ⟨0, 18285568, 3184332799968902⟩ qq679
                                                                                have qq2118 := @Cash.Proof.aj ℝ qq11 qq2117 (Cash.Proof.node qq2114 qq2115)
                                                                                have qq2119 := Cash.Proof.heqMul _ _ _ qq2110 (Cash.Proof.mulL _ _ _ _ _ _ qq2111 qq2116 qq2118)
                                                                                have qq2120 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2121 := @Cash.Proof.cLeaf ℝ qq11 qq226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2122 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq784)
                                                                                have qq2123 := Cash.L.sqLinked _ _ _ _ _ _ qq117 qq782 qq233 qq2120 (Cash.Proof.left0 _ _ _ _ _ qq2121 qq2122)
                                                                                have qq2124 := @Cash.Proof.cLeaf ℝ qq11 qq784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2125 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq226) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq784) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq226) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq784) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2121 qq2124 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2126 := Cash.L.negD _ _ 4 qq2125 (Cash.L.packD _ _ qq2123)
                                                                                have qq2127 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq11 qq784) rfl
                                                                                let qq2129 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq784
                                                                                have qq2130 := Cash.Proof.mulL _ _ _ _ _ _ qq2127 qq2128 (@Cash.Proof.aj ℝ qq11 qq227 qq2129)
                                                                                have qq2131 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl) qq2130 qq2126
                                                                                have qq2132 := @Cash.L.unpackD ℝ qq11 (Cash.Proof.node qq227 qq2129) Cash.Proof.Kind.eq qq2131
                                                                                have qq2133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5851381760000, 3184332799968902⟩) (⟨0, 5851381760000, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5851381760000, 3184332799968902⟩) (⟨2925690880000, 0, 3184332799968902⟩)
                                                                                  (@Cash.Proof.epsR ℝ qq11 qq784) rfl
                                                                                let qq2135 := Cash.Proof.leaf ⟨0, 5851381760000, 3184332799968902⟩ qq226
                                                                                let qq2136 := Cash.Proof.leaf ⟨2925690880000, 0, 3184332799968902⟩ qq784
                                                                                have qq2137 := Cash.Proof.mulL _ _ _ _ _ _ qq2133 qq2134 (@Cash.Proof.aj ℝ qq11 qq2135 qq2136)
                                                                                let qq2138 := Cash.Proof.node qq2115 qq2136
                                                                                have qq2139 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2115 qq2136) (@Cash.Proof.aj ℝ qq11 qq2114 qq2138)
                                                                                let qq2140 := Cash.Proof.node qq2114 qq2138
                                                                                have qq2141 := Cash.Proof.right1 _ _ _ _ _ qq2139 (@Cash.Proof.aj ℝ qq11 qq2135 qq2140)
                                                                                have qq2142 := @Cash.Proof.aj ℝ qq11 qq2117 (Cash.Proof.node qq2135 qq2140)
                                                                                have qq2143 := Cash.Proof.hadd _ _ _ _ _ qq2119 (Cash.Proof.heqMul _ _ _ qq2132 qq2137) (Cash.Proof.left1 _ _ _ _ _ qq2141 qq2142)
                                                                                let qq2144 := Cash.Proof.node qq2095 qq2138
                                                                                have qq2145 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2095 qq2138) (@Cash.Proof.aj ℝ qq11 qq2114 qq2144)
                                                                                let qq2146 := Cash.Proof.node qq2135 qq2094
                                                                                let qq2147 := Cash.Proof.node qq2114 qq2144
                                                                                have qq2148 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2094 qq2135) qq2145 (@Cash.Proof.aj ℝ qq11 qq2146 qq2147)
                                                                                have qq2149 := @Cash.Proof.aj ℝ qq11 qq2117 (Cash.Proof.node qq2146 qq2147)
                                                                                have qq2150 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2091 qq2096) qq2143 (Cash.Proof.right1 _ _ _ _ _ qq2148 qq2149)
                                                                                let qq2151 := Cash.Proof.leaf ⟨17857, 0, 12737331199875611⟩ qq1075
                                                                                let qq2152 := Cash.Proof.leaf ⟨0, 17857, 25474662399751223⟩ qq875
                                                                                let qq2153 := Cash.Proof.node qq2152 qq2076
                                                                                let qq2154 := Cash.Proof.node qq2153 qq2144
                                                                                have qq2155 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2153 qq2144) (@Cash.Proof.aj ℝ qq11 qq2114 qq2154)
                                                                                let qq2156 := Cash.Proof.node qq2075 qq2146
                                                                                let qq2157 := Cash.Proof.node qq2114 qq2154
                                                                                have qq2158 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2075 qq2146) qq2155 (@Cash.Proof.aj ℝ qq11 qq2156 qq2157)
                                                                                have qq2159 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2117 qq2151) (Cash.Proof.node qq2156 qq2157)
                                                                                have qq2160 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2151 qq2117) qq2158 qq2159
                                                                                have qq2161 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2078 qq2150 qq2160
                                                                                have qq2162 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨237712384, 0, 1061444266656300⟩) (⟨0, 18285568, 3184332799968902⟩) (⟨694851584, 0, 3184332799968902⟩) rfl
                                                                                let qq2163 := Cash.Proof.leaf ⟨694851584, 0, 3184332799968902⟩ qq56
                                                                                have qq2164 := Cash.Proof.left0 _ _ _ _ _ qq2162 (@Cash.Proof.aj ℝ qq11 qq2163 qq1970)
                                                                                let qq2165 := Cash.Proof.node qq2163 qq1970
                                                                                have qq2166 := Cash.Proof.left0 _ _ _ _ _ qq2164 (@Cash.Proof.aj ℝ qq11 qq2165 qq2014)
                                                                                let qq2167 := Cash.Proof.node qq2165 qq2014
                                                                                have qq2168 := Cash.Proof.left1 _ _ _ _ _ qq2166 (@Cash.Proof.aj ℝ qq11 qq2037 qq2167)
                                                                                have qq2169 := @Cash.Proof.cLeaf ℝ qq11 qq323 (⟨0, 714280000, 3184332799968902⟩) (⟨714280000, 0, 3184332799968902⟩) rfl
                                                                                have qq2170 := @Cash.Proof.right0 ℝ _ qq2095 qq2138 qq2026 Cash.Proof.z qq2138 qq2169 (@Cash.Proof.azl ℝ qq11 qq2138)
                                                                                let qq2171 := Cash.Proof.node qq2153 qq2138
                                                                                have qq2172 := @Cash.Proof.right1 ℝ _ qq2153 qq2144 qq2026 qq2138 qq2171 qq2170 (@Cash.Proof.aj ℝ qq11 qq2153 qq2138)
                                                                                let qq2173 := Cash.Proof.node qq2037 qq2167
                                                                                have qq2174 := Cash.Proof.both _ _ _ _ _ _ _ qq2168 qq2172 (@Cash.Proof.aj ℝ qq11 qq2173 qq2171)
                                                                                let qq2175 := Cash.Proof.node qq2094 qq1993
                                                                                have qq2176 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1993 qq2094) (@Cash.Proof.aj ℝ qq11 qq2135 qq2175)
                                                                                let qq2177 := Cash.Proof.node qq1969 qq2075
                                                                                let qq2178 := Cash.Proof.node qq2135 qq2175
                                                                                have qq2179 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1969 qq2075) qq2176 (@Cash.Proof.aj ℝ qq11 qq2177 qq2178)
                                                                                let qq2180 := Cash.Proof.node qq2177 qq2178
                                                                                let qq2181 := Cash.Proof.node qq2173 qq2171
                                                                                have qq2182 := Cash.Proof.both _ _ _ _ _ _ _ qq2179 qq2174 (@Cash.Proof.aj ℝ qq11 qq2180 qq2181)
                                                                                let qq2183 := Cash.Proof.node qq1897 qq2117
                                                                                let qq2184 := Cash.Proof.node qq2151 qq2035
                                                                                have qq2185 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1897 qq2117) (@Cash.Proof.ajs ℝ qq11 qq2035 qq2151) (@Cash.Proof.aj ℝ qq11 qq2183 qq2184)
                                                                                have qq2186 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2183 qq2184) (Cash.Proof.node qq2180 qq2181)
                                                                                have qq2187 := Cash.Proof.both _ _ _ _ _ _ _ qq2185 qq2182 qq2186
                                                                                have qq2188 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2044 qq2161 qq2187
                                                                                have qq2189 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 1371417599982143, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1897
                                                                                let qq2190 := Cash.Proof.node qq1897 (Cash.Proof.leaf ⟨0, 1371417599982143, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2191 := Cash.Proof.left1 _ _ _ _ _ qq2189 (@Cash.Proof.aj ℝ qq11 qq1603 qq2190)
                                                                                let qq2192 := Cash.Proof.node qq1639 qq2117
                                                                                have qq2193 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1639 qq2117) (@Cash.Proof.aj ℝ qq11 qq2192 qq1559)
                                                                                let qq2194 := Cash.Proof.node qq1603 qq2190
                                                                                let qq2195 := Cash.Proof.node qq2192 qq1559
                                                                                have qq2196 := Cash.Proof.both _ _ _ _ _ _ _ qq2191 qq2193 (@Cash.Proof.aj ℝ qq11 qq2194 qq2195)
                                                                                have qq2197 := @Cash.Proof.aj ℝ qq11 qq1826 (Cash.Proof.node qq2194 qq2195)
                                                                                have qq2198 := @Cash.Proof.cLeaf ℝ qq11 qq528 (⟨0, 17857, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) rfl
                                                                                have qq2199 := @Cash.Proof.azl ℝ qq11 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2200 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2011
                                                                                have qq2201 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2198 qq2199) qq2200
                                                                                let qq2202 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2011
                                                                                have qq2203 := Cash.Proof.right1 _ _ _ _ _ qq2201 (@Cash.Proof.aj ℝ qq11 qq1935 qq2202)
                                                                                have qq2204 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1510 qq2151) (Cash.Proof.node qq1935 qq2202)
                                                                                have qq2205 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq1510 qq2151) qq2203 qq2204
                                                                                have qq2206 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2196 qq2197) qq2205 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2207 := @Cash.Proof.cLeaf ℝ qq11 qq1019 (⟨0, 71428, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) rfl
                                                                                have qq2208 := @Cash.Proof.left0 ℝ _ qq1511 qq1609 qq1969 Cash.Proof.z qq1609 qq2207 (@Cash.Proof.azl ℝ qq11 qq1609)
                                                                                have qq2209 := @Cash.Proof.cLeaf ℝ qq11 qq1531 (⟨292569088, 0, 3184332799968902⟩) (⟨0, 292569088, 3184332799968902⟩) rfl
                                                                                have qq2210 := @Cash.Proof.left0 ℝ _ qq1537 qq1859 qq2075 Cash.Proof.z qq1859 qq2209 (@Cash.Proof.azl ℝ qq11 qq1859)
                                                                                have qq2211 := @Cash.Proof.both ℝ _ qq1610 qq1861 qq1969 qq2075 qq1609 qq1859 (Cash.Proof.node qq1609 qq1859) qq2208 qq2210
                                                                                  (@Cash.Proof.aj ℝ qq11 qq1609 qq1859)
                                                                                have qq2212 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1609 qq1859) qq1667
                                                                                have qq2213 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨2377123840000, 0, 1061444266656300⟩) (⟨0, 5851381760000, 3184332799968902⟩)
                                                                                  (⟨1279989760000, 0, 3184332799968902⟩) rfl
                                                                                let qq2214 := Cash.Proof.leaf ⟨1279989760000, 0, 3184332799968902⟩ qq226
                                                                                have qq2215 := Cash.Proof.left1 _ _ _ _ _ qq2213 (@Cash.Proof.aj ℝ qq11 qq1866 qq2214)
                                                                                have qq2216 := @Cash.Proof.cLeaf ℝ qq11 qq1774 (⟨1428560000, 0, 3184332799968902⟩) (⟨0, 1428560000, 3184332799968902⟩) rfl
                                                                                have qq2217 := @Cash.Proof.left1 ℝ _ qq1816 qq1780 qq2094 Cash.Proof.z qq1816 qq2216 (@Cash.Proof.azr ℝ qq11 qq1816)
                                                                                have qq2218 := @Cash.Proof.cLeaf ℝ qq11 qq1800 (⟨1142848, 0, 3184332799968902⟩) (⟨0, 1142848, 3184332799968902⟩) rfl
                                                                                have qq2219 := @Cash.Proof.left1 ℝ _ qq1793 (Cash.Proof.leaf ⟨1142848, 0, 3184332799968902⟩ qq1800) qq1993 Cash.Proof.z qq1793 qq2218
                                                                                  (@Cash.Proof.azr ℝ qq11 qq1793)
                                                                                have qq2220 := Cash.Proof.both _ _ _ _ _ _ _ qq2217 qq2219 (@Cash.Proof.aj ℝ qq11 qq1816 qq1793)
                                                                                have qq2221 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1866 qq2214) (Cash.Proof.node qq1816 qq1793)
                                                                                have qq2222 := Cash.Proof.both _ _ _ _ _ _ _ qq2215 qq2220 qq2221
                                                                                have qq2223 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2211 qq2212) qq2222 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2224 := @Cash.Proof.cLeaf ℝ qq11 qq224 (⟨0, 7142800000000, 3184332799968902⟩) (⟨7142800000000, 0, 3184332799968902⟩) rfl
                                                                                have qq2225 := @Cash.Proof.cLeaf ℝ qq11 qq1786 (⟨0, 57142400000000, 3184332799968902⟩) (⟨57142400000000, 0, 3184332799968902⟩) rfl
                                                                                have qq2226 := @Cash.Proof.right1 ℝ _ qq1917 qq1936 qq1794 Cash.Proof.z qq1917 qq2225 (@Cash.Proof.azr ℝ qq11 qq1917)
                                                                                have qq2227 := @Cash.Proof.both ℝ _ qq1713 qq1794 qq1898 qq1951 Cash.Proof.z qq1917 qq1917 qq2224 qq2226 (@Cash.Proof.azl ℝ qq11 qq1917)
                                                                                have qq2228 := @Cash.Proof.cLeaf ℝ qq11 qq1738 (⟨0, 1142848, 3184332799968902⟩) (⟨1142848, 0, 3184332799968902⟩) rfl
                                                                                have qq2229 := @Cash.Proof.cLeaf ℝ qq11 qq1771 (⟨0, 2857120000, 3184332799968902⟩) (⟨2857120000, 0, 3184332799968902⟩) rfl
                                                                                have qq2230 := @Cash.Proof.both ℝ _ qq1746 qq1781 qq1991 qq2012 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2228 qq2229 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2231 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨0, 585138176, 3184332799968902⟩) (⟨694851584, 0, 3184332799968902⟩) (⟨36571136, 0, 1061444266656300⟩) rfl
                                                                                let qq2232 := Cash.Proof.leaf ⟨36571136, 0, 1061444266656300⟩ qq56
                                                                                have qq2233 := Cash.Proof.right0 _ _ _ _ _ qq2231 (@Cash.Proof.aj ℝ qq11 qq2232 qq1970)
                                                                                let qq2234 := Cash.Proof.node qq2232 qq1970
                                                                                have qq2235 := Cash.Proof.both _ _ _ _ _ _ _ qq2233 qq2230 (@Cash.Proof.azr ℝ qq11 qq2234)
                                                                                have qq2236 := Cash.Proof.both _ _ _ _ _ _ _ qq2227 qq2235 (@Cash.Proof.aj ℝ qq11 qq1917 qq2234)
                                                                                have qq2237 := @Cash.Proof.cLeaf ℝ qq11 qq1677 (⟨0, 146284544, 3184332799968902⟩) (⟨146284544, 0, 3184332799968902⟩) rfl
                                                                                have qq2238 := @Cash.Proof.right1 ℝ _ qq2152 qq2076 qq1685 Cash.Proof.z qq2152 qq2237 (@Cash.Proof.azr ℝ qq11 qq2152)
                                                                                have qq2239 := @Cash.Proof.right0 ℝ _ qq2153 qq2138 qq1685 qq2152 (Cash.Proof.node qq2152 qq2138) qq2238 (@Cash.Proof.aj ℝ qq11 qq2152 qq2138)
                                                                                have qq2240 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq1917 qq2234) (Cash.Proof.node qq2152 qq2138)
                                                                                have qq2241 := Cash.Proof.both _ _ _ _ _ _ _ qq2236 qq2239 qq2240
                                                                                have qq2242 := Cash.Proof.both _ _ _ _ _ _ _ qq2223 qq2241 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2243 := Cash.Proof.both _ _ _ _ _ _ _ qq2206 qq2242 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2245 := @Cash.Proof.cLeaf ℝ qq11 qq50 (⟨73142272, 0, 3184332799968902⟩) (⟨0, 73142272, 3184332799968902⟩) rfl
                                                                                have qq2246 := @Cash.Proof.cLeaf ℝ qq11 qq380 (⟨91427840000, 0, 3184332799968902⟩) (⟨0, 91427840000, 3184332799968902⟩) rfl
                                                                                have qq2247 := @Cash.Proof.both ℝ _ qq552 qq579 qq1734 qq1765 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2245 qq2246 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2248 := @Cash.Proof.cLeaf ℝ qq11 qq654 (⟨11428480000, 0, 3184332799968902⟩) (⟨0, 11428480000, 3184332799968902⟩) rfl
                                                                                have qq2249 := @Cash.Proof.cLeaf ℝ qq11 qq679 (⟨18285568, 0, 3184332799968902⟩) (⟨0, 18285568, 3184332799968902⟩) rfl
                                                                                have qq2250 := @Cash.Proof.both ℝ _ qq660 qq685 qq1639 qq2117 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2248 qq2249 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2251 := @Cash.Proof.cLeaf ℝ qq11 qq743 (⟨4571392, 0, 3184332799968902⟩) (⟨0, 4571392, 3184332799968902⟩) rfl
                                                                                have qq2252 := @Cash.Proof.both ℝ _ qq830 qq749 qq2192 qq1559 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2250 qq2251 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2253 := @Cash.Proof.cLeaf ℝ qq11 qq396 (⟨142856, 0, 3184332799968902⟩) (⟨0, 142856, 3184332799968902⟩) rfl
                                                                                have qq2254 := @Cash.Proof.cLeaf ℝ qq11 qq418 (⟨14285600000000, 0, 3184332799968902⟩) (⟨0, 14285600000000, 3184332799968902⟩) rfl
                                                                                have qq2255 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                  (⟨4555750399951046, 0, 3184332799968902⟩) (⟨0, 1371417599982143, 3184332799968902⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2256 := @Cash.Proof.both ℝ _ qq602 (Cash.Proof.leaf ⟨4555750399951046, 0, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1897 (Cash.Proof.leaf ⟨0, 1371417599982143, 3184332799968902⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2254 qq2255 qq1351
                                                                                have qq2257 := Cash.Proof.both _ _ _ _ _ _ _ qq2253 qq2256 qq1351
                                                                                have qq2258 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2259 := Cash.Proof.both _ _ _ _ _ _ _ qq2257 qq2252 qq2258
                                                                                have qq2260 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq552 qq579) qq1455 qq1826 (Cash.Proof.node qq2194 qq2195) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2247 qq2259 qq1351
                                                                                have qq2261 := @Cash.Proof.cLeaf ℝ qq11 qq1109 (⟨71428, 0, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) rfl
                                                                                have qq2262 := @Cash.Proof.cLeaf ℝ qq11 qq1075 (⟨0, 17857, 12737331199875611⟩) (⟨17857, 0, 12737331199875611⟩) rfl
                                                                                have qq2263 := @Cash.Proof.both ℝ _ qq1188 qq1091 qq1510 qq2151 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2261 qq2262 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2264 := @Cash.Proof.cLeaf ℝ qq11 qq1252 (⟨114284800000000, 0, 3184332799968902⟩) (⟨0, 114284800000000, 3184332799968902⟩) rfl
                                                                                have qq2265 := @Cash.Proof.cLeaf ℝ qq11 qq1372 (⟨5714240000, 0, 3184332799968902⟩) (⟨0, 5714240000, 3184332799968902⟩) rfl
                                                                                have qq2266 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2267 := Cash.Proof.both _ _ _ _ _ _ _ qq2264 (Cash.Proof.right1 _ _ _ _ _ qq2265 qq2266) qq2199
                                                                                have qq2268 := Cash.Proof.both _ _ _ _ _ _ _ qq2263 qq2267 qq2199
                                                                                have qq2269 := @Cash.Proof.cLeaf ℝ qq11 qq53 (⟨0, 73142272, 3184332799968902⟩) (⟨73142272, 0, 3184332799968902⟩) rfl
                                                                                have qq2270 := @Cash.Proof.cLeaf ℝ qq11 qq873 (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) rfl
                                                                                have qq2271 := @Cash.Proof.both ℝ _ qq549 qq1057 qq1684 qq1591 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2269 qq2270 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2272 := @Cash.Proof.cLeaf ℝ qq11 qq226 (⟨0, 1279989760000, 3184332799968902⟩) (⟨1279989760000, 0, 3184332799968902⟩) rfl
                                                                                have qq2273 := @Cash.Proof.both ℝ _ qq1479 qq1480 qq1866 qq2214 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2271 qq2272 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2274 := @Cash.Proof.cLeaf ℝ qq11 qq415 (⟨0, 28571200000000, 3184332799968902⟩) (⟨28571200000000, 0, 3184332799968902⟩) rfl
                                                                                have qq2275 := @Cash.Proof.cLeaf ℝ qq11 qq1215 (⟨0, 36571136, 3184332799968902⟩) (⟨36571136, 0, 3184332799968902⟩) rfl
                                                                                have qq2276 := @Cash.Proof.cLeaf ℝ qq11 qq361 (⟨0, 571424, 3184332799968902⟩) (⟨571424, 0, 3184332799968902⟩) rfl
                                                                                have qq2277 := @Cash.Proof.both ℝ _ qq1231 qq558 qq1735 qq1745 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2275 qq2276 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2278 := @Cash.Proof.cLeaf ℝ qq11 qq798 (⟨0, 45713920000, 3184332799968902⟩) (⟨45713920000, 0, 3184332799968902⟩) rfl
                                                                                have qq2279 := @Cash.Proof.both ℝ _ qq1482 qq805 (Cash.Proof.node qq1735 qq1745) qq1766 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2277 qq2278
                                                                                  (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2280 := Cash.Proof.both _ _ _ _ _ _ _ qq2279 qq2274 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2281 := @Cash.Proof.both ℝ _ qq1486 qq1487 (Cash.Proof.node qq1866 qq2214)
                                                                                  (Cash.Proof.node qq1816 qq1793) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2273 qq2280 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2282 := @Cash.Proof.cLeaf ℝ qq11 qq1000 (⟨0, 71428, 3184332799968902⟩) (⟨71428, 0, 3184332799968902⟩) rfl
                                                                                have qq2283 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨0, 228569600000000, 3184332799968902⟩) (⟨228569600000000, 0, 3184332799968902⟩) rfl
                                                                                have qq2284 := Cash.Proof.both _ _ _ _ _ _ _ qq2282 qq2283 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2285 := @Cash.Proof.cLeaf ℝ qq11 qq1369 (⟨0, 11428480000, 3184332799968902⟩) (⟨11428480000, 0, 3184332799968902⟩) rfl
                                                                                have qq2286 := @Cash.Proof.cLeaf ℝ qq11 qq438 (⟨0, 17857, 25474662399751223⟩) (⟨17857, 0, 25474662399751223⟩) rfl
                                                                                have qq2287 := @Cash.Proof.both ℝ _ qq1379 qq596 qq1636 (Cash.Proof.leaf
                                                                                  ⟨17857, 0, 25474662399751223⟩ qq438) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2285 qq2286 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2288 := Cash.Proof.both _ _ _ _ _ _ _ qq2284 qq2287 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2289 := Cash.Proof.both _ _ _ _ _ _ _ qq2288 qq2281 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2290 := @Cash.Proof.cLeaf ℝ qq11 qq1284 (⟨17857, 0, 6368665599937805⟩) (⟨0, 17857, 6368665599937805⟩) rfl
                                                                                have qq2291 := @Cash.Proof.cLeaf ℝ qq11 qq56 (⟨0, 36571136, 1061444266656300⟩) (⟨36571136, 0, 1061444266656300⟩) rfl
                                                                                have qq2292 := @Cash.Proof.cLeaf ℝ qq11 qq1002 (⟨71428, 0, 3184332799968902⟩) (⟨0, 71428, 3184332799968902⟩) rfl
                                                                                have qq2293 := Cash.Proof.both _ _ _ _ _ _ _ qq2291 qq2292 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2294 := @Cash.Proof.both ℝ _ qq1402 qq1496 qq1917 qq2234 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2290 qq2293 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2295 := @Cash.Proof.cLeaf ℝ qq11 qq875 (⟨17857, 0, 25474662399751223⟩) (⟨0, 17857, 25474662399751223⟩) rfl
                                                                                have qq2296 := @Cash.Proof.cLeaf ℝ qq11 qq860 (⟨0, 18285568, 3184332799968902⟩) (⟨18285568, 0, 3184332799968902⟩) rfl
                                                                                have qq2297 := @Cash.Proof.cLeaf ℝ qq11 qq784 (⟨0, 2925690880000, 3184332799968902⟩) (⟨2925690880000, 0, 3184332799968902⟩) rfl
                                                                                have qq2298 := @Cash.Proof.both ℝ _ qq868 qq794 qq2115 qq2136 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2296 qq2297 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2299 := @Cash.Proof.both ℝ _ qq1058 qq1498 qq2152 qq2138 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2295 qq2298 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2300 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq1402 qq1496) (Cash.Proof.node qq1058 qq1498) (Cash.Proof.node qq1917 qq2234)
                                                                                  (Cash.Proof.node qq2152 qq2138) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2294 qq2299 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2301 := Cash.Proof.both _ _ _ _ _ _ _ qq2289 qq2300 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2302 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq2260 qq2268 qq27) qq2301 (@Cash.Proof.azr ℝ _ _)
                                                                                have qq2306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq448) (@Eq.refl Bool true)
                                                                                have qq2307 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq11 qq455) (@Eq.refl Bool true)
                                                                                have qq2308 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq448) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq455) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) qq449 qq456
                                                                                  (Cash.Proof.node qq449 qq456) qq2306 qq2307 (@Cash.Proof.aj ℝ qq11 qq449 qq456)
                                                                                have qq2309 := @Cash.Proof.cLeaf ℝ qq11 qq448 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2310 := @Cash.Proof.cLeaf ℝ qq11 qq455 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                have qq2311 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq448) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq455) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq448) (Cash.Proof.leaf
                                                                                  ⟨4, 0, 0⟩ qq455) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2309 qq2310 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2312 := @Cash.L.topD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq448) (Cash.Proof.leaf ⟨0, 4, 0⟩ qq455))
                                                                                have qq2313 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ qq11 (⟨4, 0, 0⟩) rfl) qq2308 (Cash.L.negD _ _ _ qq2311 qq2312)
                                                                                have qq2314 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2315 := Cash.Proof.left0 _ _ _ _ _ qq2314 (@Cash.Proof.azl ℝ qq11 qq530)
                                                                                have qq2316 := Cash.Proof.left0 _ _ _ _ _ qq161 (@Cash.Proof.azl ℝ qq11 qq544)
                                                                                have qq2317 := Cash.Proof.both _ _ _ _ _ _ _ qq2316 qq533 (@Cash.Proof.azr ℝ qq11 qq544)
                                                                                have qq2318 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq434 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z qq434 qq161
                                                                                  (@Cash.Proof.azl ℝ qq11 qq434)
                                                                                have qq2319 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq434) qq439 (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ Cash.Proof.eps) qq530 qq434 Cash.Proof.z qq434 qq2318 qq533 (@Cash.Proof.azr ℝ qq11 qq434)
                                                                                have qq2320 := @Cash.Proof.cLeaf ℝ qq11 qq431 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2321 := Cash.Proof.left0 _ _ _ _ _ qq2320 (@Cash.Proof.azl ℝ qq11 qq436)
                                                                                have qq2322 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨4, 0, 0⟩) rfl) qq886 (@Cash.L.topD ℝ qq11 qq888)
                                                                                have qq2326 := @Cash.Proof.hpos ℝ qq11 (⟨17857, 0, 38211993599999999⟩) rfl
                                                                                have qq2327 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq438) rfl
                                                                                have qq2328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq2329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq433) rfl
                                                                                have qq2330 := Cash.Proof.mulL _ _ _ _ _ _ qq2328 qq2329 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2331 := Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ qq433
                                                                                let qq2332 := Cash.Proof.leaf ⟨0, 17857, 38211993599999999⟩ qq438
                                                                                have qq2333 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ Cash.Proof.eps) qq2331) qq2332
                                                                                have qq2336 := @Cash.Proof.ajs ℝ qq11 qq410 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ Cash.Proof.eps)
                                                                                let qq2337 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ Cash.Proof.eps) qq410
                                                                                let qq2338 := Cash.Proof.node qq411 qq424
                                                                                have qq2339 := Cash.Proof.both _ _ _ _ _ _ _ qq2336 (@Cash.Proof.aj ℝ qq11 qq411 qq424) (@Cash.Proof.aj ℝ qq11 qq2337 qq2338)
                                                                                let qq2340 := Cash.Proof.node qq2337 qq2338
                                                                                have qq2341 := Cash.Proof.right0 _ _ _ _ _ qq2339 (@Cash.Proof.aj ℝ qq11 qq2340 qq2331)
                                                                                have qq2342 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2340 qq2331) (Cash.Proof.node qq2332 qq425)
                                                                                have qq2344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 310969999⟩) (⟨0, 17857, 310969999⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 310969999⟩) (⟨17857, 0, 310969999⟩) (@Cash.Proof.epsR ℝ qq11 qq377) rfl
                                                                                have qq2346 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 310969999⟩) (⟨0, 17857, 310969999⟩) (@Cash.Proof.epsR ℝ qq11 qq628) rfl
                                                                                let qq2347 := Cash.Proof.leaf ⟨17857, 0, 310969999⟩ qq377
                                                                                let qq2348 := Cash.Proof.leaf ⟨0, 17857, 310969999⟩ qq628
                                                                                have qq2349 := Cash.Proof.mulL _ _ _ _ _ _ qq2345 qq2346 (@Cash.Proof.aj ℝ qq11 qq2347 qq2348)
                                                                                let qq2350 := Cash.Proof.leaf ⟨0, 17857, 310969999⟩ qq226
                                                                                have qq2351 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2347 qq2348) qq2350
                                                                                have qq2352 := Cash.Proof.heqMul _ _ _ qq639 (Cash.Proof.mulL _ _ _ _ _ _ qq2349 qq2344 qq2351)
                                                                                let qq2353 := Cash.Proof.leaf ⟨17857, 0, 4975519999⟩ qq654
                                                                                let qq2354 := Cash.Proof.node qq2347 qq2353
                                                                                have qq2355 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2347 qq2353) (@Cash.Proof.aj ℝ qq11 qq2354 qq2348)
                                                                                let qq2356 := Cash.Proof.node qq2354 qq2348
                                                                                let qq2357 := Cash.Proof.leaf ⟨0, 17857, 2487759999⟩ qq651
                                                                                have qq2358 := Cash.Proof.right0 _ _ _ _ _ qq2355 (@Cash.Proof.aj ℝ qq11 qq2356 qq2357)
                                                                                have qq2359 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2356 qq2357) qq2350
                                                                                have qq2360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519999⟩) (⟨17857, 0, 4975519999⟩) (@Cash.Proof.epsR ℝ qq11 qq654) rfl
                                                                                have qq2361 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 4975519999⟩) (⟨0, 17857, 2487759999⟩) (@Cash.Proof.epsR ℝ qq11 qq651) rfl
                                                                                have qq2362 := @Cash.Proof.mulL ℝ _ qq655 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq651) (Cash.Proof.leaf ⟨17857, 0, 4975519999⟩ Cash.Proof.eps) qq2353 qq2357
                                                                                  (Cash.Proof.node qq2353 qq2357) qq2360 qq2361 (@Cash.Proof.aj ℝ qq11 qq2353 qq2357)
                                                                                have qq2363 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq657)) qq2362
                                                                                have qq2364 := Cash.Proof.hadd _ _ _ _ _ qq2352 qq2363 (Cash.Proof.left0 _ _ _ _ _ qq2358 qq2359)
                                                                                let qq2365 := Cash.Proof.leaf ⟨17857, 0, 3109699999999⟩ qq679
                                                                                let qq2366 := Cash.Proof.node qq2354 qq2365
                                                                                have qq2367 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2354 qq2365) (@Cash.Proof.aj ℝ qq11 qq2366 qq2348)
                                                                                let qq2368 := Cash.Proof.node qq2366 qq2348
                                                                                have qq2369 := Cash.Proof.left0 _ _ _ _ _ qq2367 (@Cash.Proof.aj ℝ qq11 qq2368 qq2357)
                                                                                let qq2370 := Cash.Proof.node qq2368 qq2357
                                                                                let qq2371 := Cash.Proof.leaf ⟨0, 17857, 1554849999999⟩ qq676
                                                                                have qq2372 := Cash.Proof.right0 _ _ _ _ _ qq2369 (@Cash.Proof.aj ℝ qq11 qq2370 qq2371)
                                                                                have qq2373 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2370 qq2371) qq2350
                                                                                have qq2374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 3109699999999⟩) (⟨17857, 0, 3109699999999⟩) (@Cash.Proof.epsR ℝ qq11 qq679) rfl
                                                                                have qq2375 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 3109699999999⟩) (⟨0, 17857, 1554849999999⟩) (@Cash.Proof.epsR ℝ qq11 qq676) rfl
                                                                                have qq2376 := @Cash.Proof.mulL ℝ _ qq680 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq676) (Cash.Proof.leaf ⟨17857, 0, 3109699999999⟩ Cash.Proof.eps) qq2365 qq2371
                                                                                  (Cash.Proof.node qq2365 qq2371) qq2374 qq2375 (@Cash.Proof.aj ℝ qq11 qq2365 qq2371)
                                                                                have qq2377 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq682)) qq2376
                                                                                have qq2378 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2364 qq2377 (Cash.Proof.left0 _ _ _ _ _ qq2372 qq2373)
                                                                                have qq2379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 310969999⟩) (⟨17857, 0, 310969999⟩) (@Cash.Proof.epsR ℝ qq11 qq628) rfl
                                                                                have qq2380 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 310969999⟩) (⟨0, 17857, 155484999⟩) (@Cash.Proof.epsR ℝ qq11 qq724) rfl
                                                                                let qq2381 := Cash.Proof.leaf ⟨17857, 0, 310969999⟩ qq628
                                                                                let qq2382 := Cash.Proof.leaf ⟨0, 17857, 155484999⟩ qq724
                                                                                have qq2383 := Cash.Proof.mulL _ _ _ _ _ _ qq2379 qq2380 (@Cash.Proof.aj ℝ qq11 qq2381 qq2382)
                                                                                have qq2384 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq728)) qq2383
                                                                                have qq2385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 12438799999999⟩) (⟨17857, 0, 12438799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq743) rfl
                                                                                have qq2386 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 12438799999999⟩) (⟨0, 17857, 6219399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq740) rfl
                                                                                let qq2387 := Cash.Proof.leaf ⟨17857, 0, 12438799999999⟩ qq743
                                                                                let qq2388 := Cash.Proof.leaf ⟨0, 17857, 6219399999999⟩ qq740
                                                                                have qq2389 := Cash.Proof.mulL _ _ _ _ _ _ qq2385 qq2386 (@Cash.Proof.aj ℝ qq11 qq2387 qq2388)
                                                                                have qq2390 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq746)) qq2389
                                                                                have qq2391 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2381 qq2387) (Cash.Proof.node qq2388 qq2382)
                                                                                have qq2392 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2381 qq2387) (@Cash.Proof.ajs ℝ qq11 qq2382 qq2388) qq2391
                                                                                have qq2393 := @Cash.Proof.cLeaf ℝ qq11 qq628 (⟨0, 17857, 310969999⟩) (⟨17857, 0, 310969999⟩) rfl
                                                                                have qq2394 := @Cash.Proof.right0 ℝ _ qq2381 qq2387 qq2348 Cash.Proof.z qq2387 qq2393 (@Cash.Proof.azl ℝ qq11 qq2387)
                                                                                let qq2395 := Cash.Proof.node qq2366 qq2387
                                                                                have qq2396 := @Cash.Proof.left1 ℝ _ qq2366 qq2348 (Cash.Proof.node qq2381 qq2387) qq2387 qq2395 qq2394 (@Cash.Proof.aj ℝ qq11 qq2366 qq2387)
                                                                                have qq2397 := Cash.Proof.left0 _ _ _ _ _ qq2396 (@Cash.Proof.aj ℝ qq11 qq2395 qq2357)
                                                                                let qq2398 := Cash.Proof.node qq2388 qq2371
                                                                                have qq2399 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2371 qq2388) (@Cash.Proof.aj ℝ qq11 qq2398 qq2382)
                                                                                let qq2400 := Cash.Proof.node qq2395 qq2357
                                                                                let qq2401 := Cash.Proof.node qq2398 qq2382
                                                                                have qq2402 := Cash.Proof.both _ _ _ _ _ _ _ qq2397 qq2399 (@Cash.Proof.aj ℝ qq11 qq2400 qq2401)
                                                                                have qq2403 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2400 qq2401) qq2350
                                                                                have qq2404 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2378 (Cash.Proof.hadd _ _ _ _ _ qq2384 qq2390 qq2392)
                                                                                  (Cash.Proof.left0 _ _ _ _ _ qq2402 qq2403)
                                                                                let qq2405 := Cash.Proof.node qq2338 qq2395
                                                                                have qq2406 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2338 qq2395) (@Cash.Proof.aj ℝ qq11 qq2405 qq2357)
                                                                                let qq2407 := Cash.Proof.node qq2405 qq2357
                                                                                have qq2408 := Cash.Proof.left1 _ _ _ _ _ qq2406 (@Cash.Proof.aj ℝ qq11 qq2337 qq2407)
                                                                                let qq2409 := Cash.Proof.node qq2388 qq2331
                                                                                have qq2410 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2331 qq2388) (@Cash.Proof.aj ℝ qq11 qq2409 qq2371)
                                                                                let qq2411 := Cash.Proof.node qq2409 qq2371
                                                                                have qq2412 := Cash.Proof.right0 _ _ _ _ _ qq2410 (@Cash.Proof.aj ℝ qq11 qq2411 qq2382)
                                                                                let qq2413 := Cash.Proof.node qq2337 qq2407
                                                                                let qq2414 := Cash.Proof.node qq2411 qq2382
                                                                                have qq2415 := Cash.Proof.both _ _ _ _ _ _ _ qq2408 qq2412 (@Cash.Proof.aj ℝ qq11 qq2413 qq2414)
                                                                                let qq2416 := Cash.Proof.node qq2350 qq425
                                                                                have qq2417 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq425 qq2350) (@Cash.Proof.aj ℝ qq11 qq2332 qq2416)
                                                                                have qq2418 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2413 qq2414) (Cash.Proof.node qq2332 qq2416)
                                                                                have qq2419 := Cash.Proof.both _ _ _ _ _ _ _ qq2415 qq2417 qq2418
                                                                                let qq2422 := Cash.Proof.pre (Cash.L.Lg qq463) 1 Cash.Proof.eps
                                                                                let qq2423 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq2422
                                                                                let qq2424 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2423) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq433)
                                                                                have qq2425 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq463
                                                                                have qq2426 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2423
                                                                                have qq2427 := @Cash.Proof.cLeaf ℝ qq11 qq2422 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2428 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ qq2422) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2423 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq34 qq2427 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2429 := Cash.Proof.left0 _ _ _ _ _ qq2428 (@Cash.Proof.azl ℝ qq11 qq434)
                                                                                have qq2430 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq12 qq2425 qq443 qq490 qq2426 qq2429
                                                                                let qq2433 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq430 32 Cash.Proof.eps)
                                                                                have qq2435 := fun (qq2432 : Cash.L.D qq2433 6) => Cash.L.Product.conflict _ _ _ qq486 _ _ _ (Cash.L.refute _ _ qq1652) (Cash.L.refute _ _ qq1652) qq2432 rfl
                                                                                have qq2437 := fun (qq2431 : Cash.L.D qq463 6) => Cash.L.Product.conflict _ _ _ qq488 _ _ _ (Cash.L.refute _ _ qq2435) (Cash.L.refute _ _ qq2435) qq2431 rfl
                                                                                have qq2438 := @Cash.L.weaken ℝ _ qq463 1 3 rfl (Cash.L.refute _ _ qq2437)
                                                                                have qq2439 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq465 qq2438
                                                                                have qq2440 := @Cash.Proof.cLeaf ℝ qq11 qq433 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq2441 := @Cash.Proof.cLeaf ℝ qq11 qq2422 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have qq2442 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2423
                                                                                  (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                  ⟨0, 1, 0⟩ qq2422) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq29 qq2441 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2443 := Cash.Proof.both _ _ _ _ _ _ _ qq2442 qq2440 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2445 := fun (qq2421 : Cash.L.D qq2424 3) => Cash.L.orClash _ _ _ _ qq2430 qq2439 (Cash.L.negD _ _ _ qq2443 qq2421)
                                                                                have qq2446 := @Cash.L.unpackD ℝ qq11 qq2424 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2445)
                                                                                have qq2447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq433) rfl
                                                                                have qq2448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) qq23 rfl
                                                                                have qq2449 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq2422)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq2450 := Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ qq2422
                                                                                have qq2451 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2450
                                                                                let qq2452 := Cash.Proof.leaf ⟨0, 17857, 38211993599999999⟩ qq433
                                                                                have qq2453 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2450) qq2452
                                                                                have qq2454 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq2448 qq2449 qq2451) qq2447 qq2453
                                                                                let qq2455 := Cash.Proof.leaf ⟨17857, 0, 2487759999⟩ qq651
                                                                                let qq2456 := Cash.Proof.node qq2455 qq2450
                                                                                have qq2457 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2456
                                                                                have qq2458 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2455 qq2450) qq2457
                                                                                let qq2459 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2456
                                                                                have qq2460 := Cash.Proof.right0 _ _ _ _ _ qq2458 (@Cash.Proof.aj ℝ qq11 qq2459 qq2452)
                                                                                let qq2461 := Cash.Proof.leaf ⟨0, 17857, 1243879999⟩ qq798
                                                                                have qq2462 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2459 qq2452) qq2461
                                                                                have qq2463 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 2487759999⟩) (⟨17857, 0, 2487759999⟩) (@Cash.Proof.epsR ℝ qq11 qq651) rfl
                                                                                have qq2464 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 2487759999⟩) (⟨0, 17857, 1243879999⟩) (@Cash.Proof.epsR ℝ qq11 qq798) rfl
                                                                                have qq2465 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq651) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq798) (Cash.Proof.leaf
                                                                                  ⟨17857, 0, 2487759999⟩ Cash.Proof.eps) qq2455 qq2461 (Cash.Proof.node qq2455 qq2461) qq2463 qq2464 (@Cash.Proof.aj ℝ qq11 qq2455 qq2461)
                                                                                have qq2466 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq802)) qq2465
                                                                                have qq2467 := Cash.Proof.hadd _ _ _ _ _ qq2466 (Cash.Proof.heqMul _ _ _ qq2446 qq2454) (Cash.Proof.left0 _ _ _ _ _ qq2460 qq2462)
                                                                                have qq2468 := @Cash.L.linkAtom ℝ qq11 Cash.L.Rules.realLaw qq2433
                                                                                let qq2469 := Cash.Proof.pre (Cash.L.Lg qq2433) 1 Cash.Proof.eps
                                                                                have qq2470 := @Cash.Proof.aLeaf ℝ qq11 qq2469 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2471 := @Cash.Proof.cLeaf ℝ qq11 qq2469 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2472 := @Cash.Proof.left1 ℝ _ qq2423 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq2469) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq2469) Cash.Proof.z qq2423 qq2471
                                                                                  (@Cash.Proof.azr ℝ qq11 qq2423)
                                                                                have qq2473 := Cash.L.sqLinked _ _ _ _ _ _ qq2468 qq2425 qq488 qq2470 qq2472
                                                                                have qq2474 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq2422) rfl
                                                                                have qq2475 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 38211993599999999⟩) (⟨17857, 0, 19105996799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq2469)
                                                                                  (@Eq.refl Bool true)
                                                                                let qq2476 := Cash.Proof.leaf ⟨17857, 0, 19105996799999999⟩ qq2469
                                                                                have qq2477 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 17857, 38211993599999999⟩ qq2422) qq2476
                                                                                have qq2478 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2473)) (Cash.Proof.mulL _ _ _ _ _ _ qq2474 qq2475 qq2477)
                                                                                have qq2479 := @Cash.Proof.cLeaf ℝ qq11 qq2422 (⟨17857, 0, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) rfl
                                                                                have qq2480 := @Cash.Proof.left1 ℝ _ qq2455 qq2450 (Cash.Proof.leaf ⟨0, 17857, 38211993599999999⟩ qq2422) Cash.Proof.z qq2455 qq2479
                                                                                  (@Cash.Proof.azr ℝ qq11 qq2455)
                                                                                have qq2481 := Cash.Proof.right0 _ _ _ _ _ qq2480 (@Cash.Proof.aj ℝ qq11 qq2455 qq2476)
                                                                                let qq2482 := Cash.Proof.node qq2455 qq2476
                                                                                have qq2483 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2482
                                                                                let qq2484 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2482
                                                                                have qq2485 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2481 qq2483) (@Cash.Proof.aj ℝ qq11 qq2484 qq2452)
                                                                                have qq2486 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2484 qq2452) qq2461
                                                                                have qq2487 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2467 qq2478 (Cash.Proof.left0 _ _ _ _ _ qq2485 qq2486)
                                                                                let qq2488 := Cash.Proof.leaf ⟨17857, 0, 38871249⟩ qq787
                                                                                let qq2489 := Cash.Proof.node qq2488 qq2482
                                                                                have qq2490 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2489
                                                                                have qq2491 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2488 qq2482) qq2490
                                                                                let qq2492 := Cash.Proof.node (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2489
                                                                                have qq2493 := Cash.Proof.right0 _ _ _ _ _ qq2491 (@Cash.Proof.aj ℝ qq11 qq2492 qq2452)
                                                                                let qq2494 := Cash.Proof.leaf ⟨0, 17857, 19435624⟩ qq784
                                                                                have qq2495 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2492 qq2452) (Cash.Proof.node qq2461 qq2494)
                                                                                have qq2496 := Cash.Proof.both _ _ _ _ _ _ _ qq2493 (@Cash.Proof.ajs ℝ qq11 qq2494 qq2461) qq2495
                                                                                have qq2497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38871249⟩) (⟨17857, 0, 38871249⟩) (@Cash.Proof.epsR ℝ qq11 qq787) rfl
                                                                                have qq2498 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 38871249⟩) (⟨0, 17857, 19435624⟩) (@Cash.Proof.epsR ℝ qq11 qq784) rfl
                                                                                have qq2499 := @Cash.Proof.mulL ℝ _ qq788 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq784) (Cash.Proof.leaf ⟨17857, 0, 38871249⟩ Cash.Proof.eps) qq2488 qq2494
                                                                                  (Cash.Proof.node qq2488 qq2494) qq2497 qq2498 (@Cash.Proof.aj ℝ qq11 qq2488 qq2494)
                                                                                have qq2500 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq790)) qq2499
                                                                                have qq2501 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq2500 qq2487 qq2496
                                                                                have qq2502 := @Cash.Proof.aj ℝ qq11 qq424 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2503 := Cash.Proof.node qq424 (Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2504 := Cash.Proof.left1 _ _ _ _ _ qq2502 (@Cash.Proof.aj ℝ qq11 qq411 qq2503)
                                                                                let qq2505 := Cash.Proof.node qq411 qq2503
                                                                                have qq2506 := Cash.Proof.left0 _ _ _ _ _ qq2504 (@Cash.Proof.aj ℝ qq11 qq2505 qq2395)
                                                                                have qq2507 := @Cash.Proof.cLeaf ℝ qq11 qq651 (⟨0, 17857, 2487759999⟩) (⟨17857, 0, 2487759999⟩) rfl
                                                                                have qq2508 := @Cash.Proof.right0 ℝ _ qq2455 qq2476 qq2357 Cash.Proof.z qq2476 qq2507 (@Cash.Proof.azl ℝ qq11 qq2476)
                                                                                let qq2509 := Cash.Proof.node qq2488 qq2476
                                                                                have qq2510 := @Cash.Proof.right1 ℝ _ qq2488 qq2482 qq2357 qq2476 qq2509 qq2508 (@Cash.Proof.aj ℝ qq11 qq2488 qq2476)
                                                                                let qq2511 := Cash.Proof.node qq2505 qq2395
                                                                                have qq2512 := Cash.Proof.both _ _ _ _ _ _ _ qq2506 qq2510 (@Cash.Proof.aj ℝ qq11 qq2511 qq2509)
                                                                                have qq2513 := @Cash.Proof.aj ℝ qq11 qq2337 (Cash.Proof.node qq2511 qq2509)
                                                                                have qq2514 := @Cash.Proof.cLeaf ℝ qq11 qq433 (⟨17857, 0, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) rfl
                                                                                have qq2515 := @Cash.Proof.left1 ℝ _ qq2388 qq2331 qq2452 Cash.Proof.z qq2388 qq2514 (@Cash.Proof.azr ℝ qq11 qq2388)
                                                                                have qq2516 := @Cash.Proof.left0 ℝ _ qq2409 qq2371 qq2452 qq2388 qq2398 qq2515 (@Cash.Proof.aj ℝ qq11 qq2388 qq2371)
                                                                                have qq2517 := @Cash.Proof.left0 ℝ _ qq2411 qq2382 qq2452 qq2398 qq2401 qq2516 (@Cash.Proof.aj ℝ qq11 qq2398 qq2382)
                                                                                have qq2518 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2512 qq2513) qq2517 (@Cash.Proof.aj ℝ _ _ qq2401)
                                                                                let qq2519 := Cash.Proof.node qq2461 qq425
                                                                                have qq2520 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq425 qq2461) (@Cash.Proof.aj ℝ qq11 qq2350 qq2519)
                                                                                let qq2521 := Cash.Proof.node qq2350 qq2519
                                                                                have qq2522 := Cash.Proof.left1 _ _ _ _ _ qq2520 (@Cash.Proof.aj ℝ qq11 qq2332 qq2521)
                                                                                have qq2523 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2332 qq2521) qq2494
                                                                                have qq2524 := Cash.Proof.both _ _ _ _ _ _ _ qq2518 (Cash.Proof.right0 _ _ _ _ _ qq2522 qq2523) (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2526 := @Cash.Proof.aLeaf ℝ qq11 Cash.Proof.eps (⟨131329442302737834816424394320303, 0, 1910599679999999999999999⟩) (⟨17857, 0, 38211993599999999⟩)
                                                                                  (⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩) rfl
                                                                                have qq2527 := @Cash.Proof.cLeaf ℝ qq11 qq364 (⟨17857, 0, 199020799999999⟩) (⟨0, 17857, 199020799999999⟩) rfl
                                                                                have qq2528 := @Cash.Proof.left1 ℝ _ qq352 (Cash.Proof.leaf ⟨17857, 0, 199020799999999⟩ qq364) qq410 Cash.Proof.z qq352 qq2527 (@Cash.Proof.azr ℝ qq11 qq352)
                                                                                have qq2529 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩ Cash.Proof.eps) qq352
                                                                                have qq2530 := Cash.Proof.both _ _ _ _ _ _ _ qq2526 qq2528 qq2529
                                                                                let qq2531 := Cash.Proof.node (Cash.Proof.leaf ⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩ Cash.Proof.eps) qq352
                                                                                have qq2532 := Cash.Proof.left0 _ _ _ _ _ qq2530 (@Cash.Proof.aj ℝ qq11 qq2531 qq386)
                                                                                have qq2533 := @Cash.Proof.cLeaf ℝ qq11 qq377 (⟨0, 17857, 310969999⟩) (⟨17857, 0, 310969999⟩) rfl
                                                                                have qq2534 := @Cash.Proof.right0 ℝ _ qq2347 qq2353 (Cash.Proof.leaf ⟨0, 17857, 310969999⟩ qq377) Cash.Proof.z qq2353 qq2533 (@Cash.Proof.azl ℝ qq11 qq2353)
                                                                                have qq2535 := Cash.Proof.right0 _ _ _ _ _ qq2534 (@Cash.Proof.aj ℝ qq11 qq2353 qq2365)
                                                                                let qq2536 := Cash.Proof.node qq2353 qq2365
                                                                                have qq2537 := Cash.Proof.right0 _ _ _ _ _ qq2535 (@Cash.Proof.aj ℝ qq11 qq2536 qq2387)
                                                                                have qq2538 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                  (⟨0, 1894683325524811473540337, 19105996799999999⟩) (⟨17857, 0, 38211993599999999⟩) (⟨0, 3789366651049622947062817, 38211993599999999⟩) rfl
                                                                                have qq2539 := @Cash.Proof.aj ℝ qq11 qq424 (Cash.Proof.leaf ⟨0, 3789366651049622947062817, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2540 := Cash.Proof.node qq424 (Cash.Proof.leaf ⟨0, 3789366651049622947062817, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2541 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2538 qq2539) (@Cash.Proof.aj ℝ qq11 qq411 qq2540)
                                                                                let qq2542 := Cash.Proof.node qq411 qq2540
                                                                                let qq2543 := Cash.Proof.node qq2536 qq2387
                                                                                have qq2544 := Cash.Proof.both _ _ _ _ _ _ _ qq2541 qq2537 (@Cash.Proof.aj ℝ qq11 qq2542 qq2543)
                                                                                let qq2545 := Cash.Proof.node qq2542 qq2543
                                                                                have qq2546 := Cash.Proof.right0 _ _ _ _ _ qq2544 (@Cash.Proof.aj ℝ qq11 qq2545 qq2509)
                                                                                have qq2547 := Cash.Proof.both _ _ _ _ _ _ _ qq2532 qq2546 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2548 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.node qq2531 qq386) (Cash.Proof.node qq2545 qq2509)) qq2401
                                                                                let qq2549 := Cash.Proof.node qq370 qq2461
                                                                                have qq2550 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq370 qq2461) (@Cash.Proof.aj ℝ qq11 qq2549 qq425)
                                                                                let qq2551 := Cash.Proof.node qq349 qq2350
                                                                                let qq2552 := Cash.Proof.node qq2549 qq425
                                                                                have qq2553 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq349 qq2350) qq2550 (@Cash.Proof.aj ℝ qq11 qq2551 qq2552)
                                                                                let qq2554 := Cash.Proof.node qq2551 qq2552
                                                                                have qq2555 := Cash.Proof.right1 _ _ _ _ _ qq2553 (@Cash.Proof.aj ℝ qq11 qq2332 qq2554)
                                                                                have qq2556 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2332 qq2554) (Cash.Proof.node qq350 qq2494)
                                                                                have qq2557 := Cash.Proof.both _ _ _ _ _ _ _ qq2555 (@Cash.Proof.aj ℝ qq11 qq350 qq2494) qq2556
                                                                                have qq2558 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2547 qq2548) qq2557 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2560 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 6219399999999⟩) (⟨17857, 0, 6219399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq740) rfl
                                                                                have qq2561 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 6219399999999⟩) (⟨0, 17857, 3109699999999⟩) (@Cash.Proof.epsR ℝ qq11 qq860) rfl
                                                                                let qq2562 := Cash.Proof.leaf ⟨17857, 0, 6219399999999⟩ qq740
                                                                                let qq2563 := Cash.Proof.leaf ⟨0, 17857, 3109699999999⟩ qq860
                                                                                have qq2564 := Cash.Proof.mulL _ _ _ _ _ _ qq2560 qq2561 (@Cash.Proof.aj ℝ qq11 qq2562 qq2563)
                                                                                have qq2565 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq864)) qq2564
                                                                                have qq2566 := @Cash.Proof.hpos ℝ qq11 (⟨17857, 0, 796083199999999⟩) rfl
                                                                                have qq2567 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1000) rfl
                                                                                have qq2568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 796083199999999⟩) (⟨17857, 0, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1002) rfl
                                                                                have qq2569 := Cash.Proof.mulL _ _ _ _ _ _ qq2567 qq2568 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2570 := Cash.Proof.leaf ⟨17857, 0, 796083199999999⟩ qq1002
                                                                                let qq2571 := Cash.Proof.leaf ⟨0, 17857, 796083199999999⟩ qq1000
                                                                                let qq2572 := Cash.Proof.node qq2570 qq2563
                                                                                have qq2573 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2563 qq2570) (@Cash.Proof.aj ℝ qq11 qq2571 qq2572)
                                                                                let qq2574 := Cash.Proof.node qq2571 qq2572
                                                                                have qq2575 := Cash.Proof.left1 _ _ _ _ _ qq2573 (@Cash.Proof.aj ℝ qq11 qq2562 qq2574)
                                                                                have qq2576 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq2565 (Cash.Proof.hmul _ _ _ _ _ qq1066 qq2566 qq2569) qq2575
                                                                                have qq2577 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 796083199999999⟩) (⟨17857, 0, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1109) rfl
                                                                                have qq2578 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 796083199999999⟩) (⟨0, 17857, 1592166399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                let qq2579 := Cash.Proof.leaf ⟨17857, 0, 796083199999999⟩ qq1109
                                                                                let qq2580 := Cash.Proof.leaf ⟨0, 17857, 1592166399999999⟩ qq1112
                                                                                have qq2581 := Cash.Proof.mulL _ _ _ _ _ _ qq2577 qq2578 (@Cash.Proof.aj ℝ qq11 qq2579 qq2580)
                                                                                have qq2582 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 38871249⟩) (⟨0, 17857, 38871249⟩) (@Cash.Proof.epsR ℝ qq11 qq787) rfl
                                                                                have qq2583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 38871249⟩) (⟨17857, 0, 77742499⟩) (@Cash.Proof.epsR ℝ qq11 qq1168) rfl
                                                                                let qq2584 := Cash.Proof.leaf ⟨0, 17857, 38871249⟩ qq787
                                                                                let qq2585 := Cash.Proof.leaf ⟨17857, 0, 77742499⟩ qq1168
                                                                                have qq2586 := Cash.Proof.mulL _ _ _ _ _ _ qq2582 qq2583 (@Cash.Proof.aj ℝ qq11 qq2584 qq2585)
                                                                                let qq2587 := Cash.Proof.node qq2579 qq2585
                                                                                have qq2588 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2579 qq2585) (@Cash.Proof.aj ℝ qq11 qq2587 qq2580)
                                                                                have qq2589 := @Cash.Proof.aj ℝ qq11 qq2584 (Cash.Proof.node qq2587 qq2580)
                                                                                have qq2590 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1162 qq2581) (Cash.Proof.heqMul _ _ _ qq1180 qq2586)
                                                                                  (Cash.Proof.right1 _ _ _ _ _ qq2588 qq2589)
                                                                                let qq2591 := Cash.Proof.leaf ⟨17857, 0, 155484999⟩ qq1098
                                                                                let qq2592 := Cash.Proof.node qq2591 qq2585
                                                                                have qq2593 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2591 qq2585) (@Cash.Proof.aj ℝ qq11 qq2579 qq2592)
                                                                                let qq2594 := Cash.Proof.leaf ⟨0, 17857, 77742499⟩ qq1095
                                                                                let qq2595 := Cash.Proof.node qq2579 qq2592
                                                                                let qq2596 := Cash.Proof.node qq2580 qq2594
                                                                                have qq2597 := Cash.Proof.both _ _ _ _ _ _ _ qq2593 (@Cash.Proof.ajs ℝ qq11 qq2594 qq2580) (@Cash.Proof.aj ℝ qq11 qq2595 qq2596)
                                                                                have qq2598 := @Cash.Proof.aj ℝ qq11 qq2584 (Cash.Proof.node qq2595 qq2596)
                                                                                have qq2599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 155484999⟩) (⟨17857, 0, 155484999⟩) (@Cash.Proof.epsR ℝ qq11 qq1098) rfl
                                                                                have qq2600 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 155484999⟩) (⟨0, 17857, 77742499⟩) (@Cash.Proof.epsR ℝ qq11 qq1095) rfl
                                                                                have qq2601 := @Cash.Proof.mulL ℝ _ qq1099 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1095) (Cash.Proof.leaf ⟨17857, 0, 155484999⟩ Cash.Proof.eps) qq2591 qq2594
                                                                                  (Cash.Proof.node qq2591 qq2594) qq2599 qq2600 (@Cash.Proof.aj ℝ qq11 qq2591 qq2594)
                                                                                have qq2602 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1101)) qq2601
                                                                                have qq2603 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq2602 qq2590 (Cash.Proof.right1 _ _ _ _ _ qq2597 qq2598)
                                                                                let qq2604 := Cash.Proof.node qq2562 qq2579
                                                                                have qq2605 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2562 qq2579) (@Cash.Proof.aj ℝ qq11 qq2604 qq2592)
                                                                                let qq2606 := Cash.Proof.node qq2604 qq2592
                                                                                have qq2607 := Cash.Proof.right0 _ _ _ _ _ qq2605 (@Cash.Proof.aj ℝ qq11 qq2606 qq2596)
                                                                                let qq2608 := Cash.Proof.node qq2606 qq2596
                                                                                have qq2609 := Cash.Proof.right1 _ _ _ _ _ qq2607 (@Cash.Proof.aj ℝ qq11 qq2584 qq2608)
                                                                                have qq2610 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2584 qq2608) qq2574
                                                                                have qq2611 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2576 qq2603 (Cash.Proof.left0 _ _ _ _ _ qq2609 qq2610)
                                                                                have qq2612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 1554849999999⟩) (⟨17857, 0, 1554849999999⟩) (@Cash.Proof.epsR ℝ qq11 qq676) rfl
                                                                                have qq2613 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 1554849999999⟩) (⟨0, 17857, 1554849999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1215) rfl
                                                                                have qq2614 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 1554849999999⟩) (⟨0, 17857, 1554849999999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq2615 := Cash.Proof.mulL _ _ _ _ _ _ qq2613 qq2614 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2616 := Cash.Proof.leaf ⟨17857, 0, 1554849999999⟩ qq676
                                                                                let qq2617 := Cash.Proof.leaf ⟨0, 17857, 1554849999999⟩ qq1215
                                                                                let qq2618 := Cash.Proof.leaf ⟨0, 17857, 1554849999999⟩ qq56
                                                                                have qq2619 := @Cash.Proof.aj ℝ qq11 qq2616 (Cash.Proof.node qq2617 qq2618)
                                                                                have qq2620 := Cash.Proof.heqMul _ _ _ qq1225 (Cash.Proof.mulL _ _ _ _ _ _ qq2612 qq2615 qq2619)
                                                                                let qq2621 := Cash.Proof.node qq2606 qq2616
                                                                                have qq2622 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2606 qq2616) (@Cash.Proof.aj ℝ qq11 qq2621 qq2596)
                                                                                let qq2623 := Cash.Proof.node qq2621 qq2596
                                                                                have qq2624 := Cash.Proof.left1 _ _ _ _ _ qq2622 (@Cash.Proof.aj ℝ qq11 qq2584 qq2623)
                                                                                let qq2625 := Cash.Proof.node qq2618 qq2570
                                                                                have qq2626 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2570 qq2618) (@Cash.Proof.aj ℝ qq11 qq2625 qq2563)
                                                                                let qq2627 := Cash.Proof.node qq2571 qq2617
                                                                                let qq2628 := Cash.Proof.node qq2625 qq2563
                                                                                have qq2629 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2571 qq2617) qq2626 (@Cash.Proof.aj ℝ qq11 qq2627 qq2628)
                                                                                have qq2630 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2584 qq2623) (Cash.Proof.node qq2627 qq2628)
                                                                                have qq2631 := Cash.Proof.both _ _ _ _ _ _ _ qq2624 qq2629 qq2630
                                                                                have qq2632 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq2611 qq2620 qq2631
                                                                                have qq2633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 77742499⟩) (⟨0, 17857, 77742499⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 77742499⟩) (⟨0, 17857, 77742499⟩) (@Cash.Proof.epsR ℝ qq11 qq1168) rfl
                                                                                have qq2635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 77742499⟩) (⟨17857, 0, 77742499⟩) (@Cash.Proof.epsR ℝ qq11 qq1095) rfl
                                                                                let qq2636 := Cash.Proof.leaf ⟨0, 17857, 77742499⟩ qq1168
                                                                                let qq2637 := Cash.Proof.leaf ⟨17857, 0, 77742499⟩ qq1095
                                                                                have qq2638 := Cash.Proof.mulL _ _ _ _ _ _ qq2634 qq2635 (@Cash.Proof.aj ℝ qq11 qq2636 qq2637)
                                                                                let qq2639 := Cash.Proof.leaf ⟨0, 17857, 77742499⟩ qq226
                                                                                have qq2640 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2636 qq2637) qq2639
                                                                                have qq2641 := Cash.Proof.heqMul _ _ _ qq1314 (Cash.Proof.mulL _ _ _ _ _ _ qq2638 qq2633 qq2640)
                                                                                have qq2642 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 1592166399999999⟩) (⟨17857, 0, 1592166399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1112) rfl
                                                                                have qq2643 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 1592166399999999⟩) (⟨0, 17857, 3184332799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq2644 := Cash.Proof.mulL _ _ _ _ _ _ qq2642 qq2643 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2645 := Cash.Proof.leaf ⟨17857, 0, 1592166399999999⟩ qq1112
                                                                                let qq2646 := Cash.Proof.node qq2645 qq2637
                                                                                have qq2647 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2645 qq2637) (@Cash.Proof.aj ℝ qq11 qq2636 qq2646)
                                                                                let qq2648 := Cash.Proof.leaf ⟨0, 17857, 3184332799999999⟩ qq1284
                                                                                have qq2649 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2636 qq2646) (Cash.Proof.node qq2639 qq2648)
                                                                                have qq2650 := Cash.Proof.both _ _ _ _ _ _ _ qq2647 (@Cash.Proof.ajs ℝ qq11 qq2648 qq2639) qq2649
                                                                                have qq2651 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1295 qq2644) qq2641 qq2650
                                                                                have qq2652 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 497551⟩) (⟨17857, 0, 497551⟩) (@Cash.Proof.epsR ℝ qq11 qq1252) rfl
                                                                                have qq2653 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 497551⟩) (⟨0, 17857, 248775⟩) (@Cash.Proof.epsR ℝ qq11 qq170) rfl
                                                                                let qq2654 := Cash.Proof.leaf ⟨17857, 0, 497551⟩ qq1252
                                                                                let qq2655 := Cash.Proof.leaf ⟨0, 17857, 248775⟩ qq170
                                                                                have qq2656 := Cash.Proof.mulL _ _ _ _ _ _ qq2652 qq2653 (@Cash.Proof.aj ℝ qq11 qq2654 qq2655)
                                                                                have qq2657 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1255)) qq2656
                                                                                let qq2658 := Cash.Proof.node qq2654 qq2646
                                                                                have qq2659 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2654 qq2646) (@Cash.Proof.aj ℝ qq11 qq2636 qq2658)
                                                                                let qq2660 := Cash.Proof.node qq2655 qq2639
                                                                                have qq2661 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2655 qq2639) (@Cash.Proof.aj ℝ qq11 qq2660 qq2648)
                                                                                have qq2662 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2636 qq2658) (Cash.Proof.node qq2660 qq2648)
                                                                                have qq2663 := Cash.Proof.both _ _ _ _ _ _ _ qq2659 qq2661 qq2662
                                                                                have qq2664 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq2657 qq2651 qq2663
                                                                                have qq2665 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 155484999⟩) (⟨0, 17857, 155484999⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2666 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 155484999⟩) (⟨0, 17857, 155484999⟩) (@Cash.Proof.epsR ℝ qq11 qq1098) rfl
                                                                                have qq2667 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 155484999⟩) (⟨17857, 0, 155484999⟩) (@Cash.Proof.epsR ℝ qq11 qq724) rfl
                                                                                let qq2668 := Cash.Proof.leaf ⟨0, 17857, 155484999⟩ qq1098
                                                                                let qq2669 := Cash.Proof.leaf ⟨17857, 0, 155484999⟩ qq724
                                                                                have qq2670 := Cash.Proof.mulL _ _ _ _ _ _ qq2666 qq2667 (@Cash.Proof.aj ℝ qq11 qq2668 qq2669)
                                                                                let qq2671 := Cash.Proof.leaf ⟨0, 17857, 155484999⟩ qq226
                                                                                have qq2672 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2668 qq2669) qq2671
                                                                                have qq2673 := Cash.Proof.heqMul _ _ _ qq1339 (Cash.Proof.mulL _ _ _ _ _ _ qq2670 qq2665 qq2672)
                                                                                have qq2674 := @Cash.Proof.aLeaf ℝ qq11 qq528 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2675 := @Cash.Proof.cLeaf ℝ qq11 qq528 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                have qq2676 := @Cash.Proof.azr ℝ qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2469)
                                                                                have qq2677 := Cash.L.sqLinked _ _ _ _ _ _ qq524 qq2468 qq486 qq2674 (Cash.Proof.left1 _ _ _ _ _ qq2675 qq2676)
                                                                                have qq2678 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 19105996799999999⟩) (⟨0, 17857, 19105996799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq2469) rfl
                                                                                have qq2679 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 19105996799999999⟩) (⟨17857, 0, 9552998399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq528) rfl
                                                                                let qq2680 := Cash.Proof.leaf ⟨0, 17857, 19105996799999999⟩ qq2469
                                                                                let qq2681 := Cash.Proof.leaf ⟨17857, 0, 9552998399999999⟩ qq528
                                                                                have qq2682 := Cash.Proof.mulL _ _ _ _ _ _ qq2678 qq2679 (@Cash.Proof.aj ℝ qq11 qq2680 qq2681)
                                                                                have qq2683 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2677)) qq2682
                                                                                let qq2684 := Cash.Proof.node qq2669 qq2681
                                                                                have qq2685 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2669 qq2681) (@Cash.Proof.aj ℝ qq11 qq2668 qq2684)
                                                                                let qq2686 := Cash.Proof.node qq2668 qq2684
                                                                                have qq2687 := Cash.Proof.right1 _ _ _ _ _ qq2685 (@Cash.Proof.aj ℝ qq11 qq2680 qq2686)
                                                                                have qq2688 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2680 qq2686) qq2671
                                                                                have qq2689 := Cash.Proof.hadd _ _ _ _ _ qq2673 qq2683 (Cash.Proof.left0 _ _ _ _ _ qq2687 qq2688)
                                                                                have qq2690 := @Cash.Proof.ajs ℝ qq11 qq2680 (Cash.Proof.leaf ⟨3789366705718627747062817, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2691 := Cash.Proof.node (Cash.Proof.leaf ⟨3789366705718627747062817, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2680
                                                                                have qq2692 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩ Cash.Proof.eps) qq2691
                                                                                let qq2693 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩ Cash.Proof.eps) qq2691
                                                                                have qq2694 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2690 qq2692) (@Cash.Proof.aj ℝ qq11 qq2693 qq2686)
                                                                                have qq2695 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2693 qq2686) qq2671
                                                                                have qq2696 := @Cash.Proof.hpos ℝ qq11 (⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩) rfl
                                                                                have qq2697 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩)
                                                                                  (⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩) (@Cash.Proof.epsL ℝ qq11 Cash.Proof.eps) rfl
                                                                                have qq2698 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩)
                                                                                  (⟨3789366705718627747062817, 0, 38211993599999999⟩) qq23 rfl
                                                                                have qq2699 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                  ⟨3789366705718627747062817, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2700 := Cash.Proof.hmul _ _ _ _ _ qq1361 qq2696 (Cash.Proof.mulL _ _ _ _ _ _ qq2697 qq2698 qq2699)
                                                                                have qq2701 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq2689 qq2700 (Cash.Proof.left0 _ _ _ _ _ qq2694 qq2695)
                                                                                let qq2702 := Cash.Proof.leaf ⟨17857, 0, 9951039999⟩ qq1372
                                                                                let qq2703 := Cash.Proof.node qq2684 qq2702
                                                                                have qq2704 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2684 qq2702) (@Cash.Proof.aj ℝ qq11 qq2668 qq2703)
                                                                                let qq2705 := Cash.Proof.node qq2668 qq2703
                                                                                have qq2706 := Cash.Proof.left1 _ _ _ _ _ qq2704 (@Cash.Proof.aj ℝ qq11 qq2693 qq2705)
                                                                                let qq2707 := Cash.Proof.leaf ⟨0, 17857, 4975519999⟩ qq1369
                                                                                have qq2708 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2693 qq2705) (Cash.Proof.node qq2707 qq2671)
                                                                                have qq2709 := Cash.Proof.both _ _ _ _ _ _ _ qq2706 (@Cash.Proof.ajs ℝ qq11 qq2671 qq2707) qq2708
                                                                                have qq2710 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 9951039999⟩) (⟨17857, 0, 9951039999⟩) (@Cash.Proof.epsR ℝ qq11 qq1372) rfl
                                                                                have qq2711 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 9951039999⟩) (⟨0, 17857, 4975519999⟩) (@Cash.Proof.epsR ℝ qq11 qq1369) rfl
                                                                                have qq2712 := @Cash.Proof.mulL ℝ _ qq1373 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1369) (Cash.Proof.leaf ⟨17857, 0, 9951039999⟩ Cash.Proof.eps) qq2702 qq2707
                                                                                  (Cash.Proof.node qq2702 qq2707) qq2710 qq2711 (@Cash.Proof.aj ℝ qq11 qq2702 qq2707)
                                                                                have qq2713 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1375)) qq2712
                                                                                have qq2714 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq2701 qq2713 qq2709
                                                                                let qq2715 := Cash.Proof.node qq2668 qq2636
                                                                                let qq2716 := Cash.Proof.node qq2658 qq2703
                                                                                have qq2717 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2636 qq2668) (@Cash.Proof.aj ℝ qq11 qq2658 qq2703) (@Cash.Proof.aj ℝ qq11 qq2715 qq2716)
                                                                                let qq2718 := Cash.Proof.node qq2715 qq2716
                                                                                have qq2719 := Cash.Proof.right1 _ _ _ _ _ qq2717 (@Cash.Proof.aj ℝ qq11 qq2693 qq2718)
                                                                                have qq2720 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 17857, 77742499⟩) (⟨0, 17857, 155484999⟩) (⟨0, 53571, 155484999⟩) rfl
                                                                                let qq2721 := Cash.Proof.node qq2655 qq2707
                                                                                let qq2722 := Cash.Proof.leaf ⟨0, 53571, 155484999⟩ qq226
                                                                                have qq2723 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2655 qq2707) qq2720 (@Cash.Proof.aj ℝ qq11 qq2721 qq2722)
                                                                                let qq2724 := Cash.Proof.node qq2721 qq2722
                                                                                have qq2725 := Cash.Proof.left0 _ _ _ _ _ qq2723 (@Cash.Proof.aj ℝ qq11 qq2724 qq2648)
                                                                                have qq2726 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2693 qq2718) (Cash.Proof.node qq2724 qq2648)
                                                                                have qq2727 := Cash.Proof.both _ _ _ _ _ _ _ qq2719 qq2725 qq2726
                                                                                have qq2728 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq2664 qq2714 qq2727
                                                                                have qq2729 := @Cash.Proof.cLeaf ℝ qq11 qq1098 (⟨17857, 0, 155484999⟩) (⟨0, 17857, 155484999⟩) rfl
                                                                                have qq2730 := @Cash.Proof.cLeaf ℝ qq11 qq1168 (⟨17857, 0, 77742499⟩) (⟨0, 17857, 77742499⟩) rfl
                                                                                have qq2731 := @Cash.Proof.both ℝ _ qq2591 qq2585 qq2668 qq2636 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2729 qq2730 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2732 := @Cash.Proof.left1 ℝ _ qq2604 qq2592 qq2715 Cash.Proof.z qq2604 qq2731 (@Cash.Proof.azr ℝ qq11 qq2604)
                                                                                have qq2733 := @Cash.Proof.left0 ℝ _ qq2606 qq2616 qq2715 qq2604 (Cash.Proof.node qq2604 qq2616) qq2732 (@Cash.Proof.aj ℝ qq11 qq2604 qq2616)
                                                                                have qq2734 := @Cash.Proof.cLeaf ℝ qq11 qq1112 (⟨0, 17857, 1592166399999999⟩) (⟨17857, 0, 1592166399999999⟩) rfl
                                                                                have qq2735 := @Cash.Proof.cLeaf ℝ qq11 qq1095 (⟨0, 17857, 77742499⟩) (⟨17857, 0, 77742499⟩) rfl
                                                                                have qq2736 := @Cash.Proof.both ℝ _ qq2580 qq2594 qq2645 qq2637 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2734 qq2735 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq2737 := @Cash.Proof.right1 ℝ _ qq2654 qq2646 qq2596 Cash.Proof.z qq2654 qq2736 (@Cash.Proof.azr ℝ qq11 qq2654)
                                                                                have qq2738 := @Cash.Proof.right0 ℝ _ qq2658 qq2703 qq2596 qq2654 (Cash.Proof.node qq2654 qq2703) qq2737 (@Cash.Proof.aj ℝ qq11 qq2654 qq2703)
                                                                                have qq2739 := Cash.Proof.both _ _ _ _ _ _ _ qq2733 qq2738 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2740 := Cash.Proof.node qq2584 qq2680
                                                                                have qq2741 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨3789366705718627747062817, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2740
                                                                                have qq2742 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2584 qq2680) qq2741
                                                                                let qq2743 := Cash.Proof.node (Cash.Proof.leaf ⟨3789366705718627747062817, 0, 38211993599999999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2740
                                                                                have qq2744 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.leaf ⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩ Cash.Proof.eps) qq2743
                                                                                have qq2745 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩ Cash.Proof.eps) qq2743)
                                                                                  (Cash.Proof.node (Cash.Proof.node qq2604 qq2616) (Cash.Proof.node qq2654 qq2703))
                                                                                have qq2746 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2742 qq2744) qq2739 qq2745
                                                                                let qq2747 := Cash.Proof.node qq2571 qq2655
                                                                                have qq2748 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2571 qq2655) (@Cash.Proof.aj ℝ qq11 qq2747 qq2707)
                                                                                let qq2749 := Cash.Proof.node qq2747 qq2707
                                                                                let qq2750 := Cash.Proof.node qq2722 qq2617
                                                                                have qq2751 := Cash.Proof.both _ _ _ _ _ _ _ qq2748 (@Cash.Proof.ajs ℝ qq11 qq2617 qq2722) (@Cash.Proof.aj ℝ qq11 qq2749 qq2750)
                                                                                let qq2752 := Cash.Proof.node qq2648 qq2625
                                                                                have qq2753 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2625 qq2648) (@Cash.Proof.aj ℝ qq11 qq2752 qq2563)
                                                                                have qq2754 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2749 qq2750) (Cash.Proof.node qq2752 qq2563)
                                                                                have qq2755 := Cash.Proof.both _ _ _ _ _ _ _ qq2751 qq2753 qq2754
                                                                                have qq2756 := Cash.Proof.both _ _ _ _ _ _ _ qq2746 qq2755 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2757 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq2632 qq2728 qq2756
                                                                                have qq2758 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                                  (⟨0, 3789366651049622947062817, 38211993599999999⟩) (⟨3789366705718627747062817, 0, 38211993599999999⟩) (⟨177959, 0, 124387⟩) rfl
                                                                                have qq2759 := @Cash.Proof.aj ℝ qq11 qq424 (Cash.Proof.leaf ⟨177959, 0, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2760 := Cash.Proof.node qq424 (Cash.Proof.leaf ⟨177959, 0, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2761 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2758 qq2759) (@Cash.Proof.aj ℝ qq11 qq411 qq2760)
                                                                                let qq2762 := Cash.Proof.node qq411 qq2760
                                                                                have qq2763 := Cash.Proof.left0 _ _ _ _ _ qq2761 (@Cash.Proof.aj ℝ qq11 qq2762 qq2543)
                                                                                have qq2764 := @Cash.Proof.cLeaf ℝ qq11 qq787 (⟨17857, 0, 38871249⟩) (⟨0, 17857, 38871249⟩) rfl
                                                                                have qq2765 := @Cash.Proof.cLeaf ℝ qq11 qq2469 (⟨17857, 0, 19105996799999999⟩) (⟨0, 17857, 19105996799999999⟩) rfl
                                                                                have qq2766 := @Cash.Proof.both ℝ _ qq2488 qq2476 qq2584 qq2680 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2764 qq2765 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                let qq2767 := Cash.Proof.node qq2762 qq2543
                                                                                have qq2768 := Cash.Proof.both _ _ _ _ _ _ _ qq2763 qq2766 (@Cash.Proof.azr ℝ qq11 qq2767)
                                                                                have qq2769 := @Cash.Proof.cLeaf ℝ qq11 Cash.Proof.eps (⟨3979680069779934388403552858191, 0, 57896959999999999999999⟩)
                                                                                  (⟨0, 3979680069779934388403552858191, 57896959999999999999999⟩) rfl
                                                                                have qq2770 := Cash.Proof.left0 _ _ _ _ _ qq2769 (@Cash.Proof.azl ℝ qq11 qq352)
                                                                                have qq2771 := Cash.Proof.left0 _ _ _ _ _ qq2770 (@Cash.Proof.aj ℝ qq11 qq352 qq386)
                                                                                have qq2772 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq352 qq386) qq2767
                                                                                have qq2773 := Cash.Proof.both _ _ _ _ _ _ _ qq2771 qq2768 qq2772
                                                                                have qq2774 := @Cash.Proof.cLeaf ℝ qq11 qq740 (⟨0, 17857, 6219399999999⟩) (⟨17857, 0, 6219399999999⟩) rfl
                                                                                have qq2775 := @Cash.Proof.right0 ℝ _ qq2562 qq2579 qq2388 Cash.Proof.z qq2579 qq2774 (@Cash.Proof.azl ℝ qq11 qq2579)
                                                                                have qq2776 := @Cash.Proof.cLeaf ℝ qq11 qq676 (⟨0, 17857, 1554849999999⟩) (⟨17857, 0, 1554849999999⟩) rfl
                                                                                have qq2777 := @Cash.Proof.both ℝ _ qq2388 qq2371 qq2604 qq2616 qq2579 Cash.Proof.z qq2579 qq2775 qq2776 (@Cash.Proof.azr ℝ qq11 qq2579)
                                                                                have qq2778 := @Cash.Proof.cLeaf ℝ qq11 qq724 (⟨0, 17857, 155484999⟩) (⟨17857, 0, 155484999⟩) rfl
                                                                                have qq2779 := @Cash.Proof.right0 ℝ _ qq2669 qq2681 qq2382 Cash.Proof.z qq2681 qq2778 (@Cash.Proof.azl ℝ qq11 qq2681)
                                                                                let qq2780 := Cash.Proof.node qq2681 qq2702
                                                                                have qq2781 := @Cash.Proof.right0 ℝ _ qq2684 qq2702 qq2382 qq2681 qq2780 qq2779 (@Cash.Proof.aj ℝ qq11 qq2681 qq2702)
                                                                                have qq2782 := Cash.Proof.right1 _ _ _ _ _ qq2781 (@Cash.Proof.aj ℝ qq11 qq2654 qq2780)
                                                                                have qq2783 := @Cash.Proof.aj ℝ qq11 qq2579 (Cash.Proof.node qq2654 qq2780)
                                                                                have qq2784 := Cash.Proof.both _ _ _ _ _ _ _ qq2777 qq2782 qq2783
                                                                                have qq2785 := Cash.Proof.both _ _ _ _ _ _ _ qq2773 qq2784 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2786 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 17857, 310969999⟩) (⟨0, 53571, 155484999⟩) (⟨0, 124999, 310969999⟩) rfl
                                                                                let qq2787 := Cash.Proof.leaf ⟨0, 124999, 310969999⟩ qq226
                                                                                have qq2788 := Cash.Proof.left1 _ _ _ _ _ qq2786 (@Cash.Proof.aj ℝ qq11 qq349 qq2787)
                                                                                let qq2789 := Cash.Proof.node qq2617 qq370
                                                                                have qq2790 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq370 qq2617) (@Cash.Proof.aj ℝ qq11 qq2789 qq2461)
                                                                                let qq2791 := Cash.Proof.node qq2789 qq2461
                                                                                have qq2792 := Cash.Proof.left0 _ _ _ _ _ qq2790 (@Cash.Proof.aj ℝ qq11 qq2791 qq425)
                                                                                let qq2793 := Cash.Proof.node qq349 qq2787
                                                                                let qq2794 := Cash.Proof.node qq2791 qq425
                                                                                have qq2795 := Cash.Proof.both _ _ _ _ _ _ _ qq2788 qq2792 (@Cash.Proof.aj ℝ qq11 qq2793 qq2794)
                                                                                let qq2796 := Cash.Proof.node qq2707 qq2332
                                                                                have qq2797 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2332 qq2707) (@Cash.Proof.aj ℝ qq11 qq2747 qq2796)
                                                                                have qq2798 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2747 qq2796) (Cash.Proof.node qq2793 qq2794)
                                                                                have qq2799 := Cash.Proof.both _ _ _ _ _ _ _ qq2797 qq2795 qq2798
                                                                                have qq2800 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨0, 17857, 777424999999⟩) (⟨0, 17857, 1554849999999⟩) (⟨0, 53571, 1554849999999⟩) rfl
                                                                                let qq2801 := Cash.Proof.leaf ⟨0, 53571, 1554849999999⟩ qq56
                                                                                have qq2802 := Cash.Proof.right0 _ _ _ _ _ qq2800 (@Cash.Proof.aj ℝ qq11 qq2801 qq2570)
                                                                                let qq2803 := Cash.Proof.node qq2801 qq2570
                                                                                have qq2804 := Cash.Proof.right1 _ _ _ _ _ qq2802 (@Cash.Proof.aj ℝ qq11 qq2648 qq2803)
                                                                                have qq2805 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2648 qq2803) (Cash.Proof.node qq2563 qq2494)
                                                                                have qq2806 := Cash.Proof.both _ _ _ _ _ _ _ qq2804 (@Cash.Proof.ajs ℝ qq11 qq2494 qq2563) qq2805
                                                                                have qq2807 := Cash.Proof.both _ _ _ _ _ _ _ qq2799 qq2806 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2808 := Cash.Proof.both _ _ _ _ _ _ _ qq2785 qq2807 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq2810 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1109) rfl
                                                                                have qq2811 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1019) rfl
                                                                                let qq2812 := Cash.Proof.leaf ⟨0, 17857, 796083199999999⟩ qq1109
                                                                                let qq2813 := Cash.Proof.leaf ⟨0, 17857, 796083199999999⟩ qq1019
                                                                                have qq2814 := Cash.Proof.mulL _ _ _ _ _ _ qq2810 qq2811 (@Cash.Proof.aj ℝ qq11 qq2812 qq2813)
                                                                                have qq2815 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 398041599999999⟩) (⟨0, 17857, 398041599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq396) rfl
                                                                                have qq2816 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 398041599999999⟩) (⟨17857, 0, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1000) rfl
                                                                                have qq2817 := Cash.Proof.mulL _ _ _ _ _ _ qq2815 qq2816 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2818 := Cash.Proof.leaf ⟨0, 17857, 398041599999999⟩ qq396
                                                                                let qq2819 := Cash.Proof.leaf ⟨17857, 0, 796083199999999⟩ qq1000
                                                                                let qq2820 := Cash.Proof.node qq2813 qq2819
                                                                                have qq2821 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2818 qq2812) qq2820
                                                                                have qq2822 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2812 qq2818) (@Cash.Proof.aj ℝ qq11 qq2813 qq2819) qq2821
                                                                                have qq2823 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1507 qq2814) (Cash.Proof.heqMul _ _ _ qq1523 qq2817) qq2822
                                                                                have qq2824 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 194356249999⟩) (⟨17857, 0, 194356249999⟩) (@Cash.Proof.epsR ℝ qq11 qq1531) rfl
                                                                                have qq2825 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 194356249999⟩) (⟨0, 17857, 97178124999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                let qq2826 := Cash.Proof.leaf ⟨17857, 0, 194356249999⟩ qq1531
                                                                                let qq2827 := Cash.Proof.leaf ⟨0, 17857, 97178124999⟩ qq56
                                                                                have qq2828 := Cash.Proof.mulL _ _ _ _ _ _ qq2824 qq2825 (@Cash.Proof.aj ℝ qq11 qq2826 qq2827)
                                                                                have qq2829 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1534)) qq2828
                                                                                have qq2830 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 12438799999999⟩) (⟨0, 17857, 12438799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq743) rfl
                                                                                have qq2831 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 12438799999999⟩) (⟨17857, 0, 24877599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                let qq2832 := Cash.Proof.leaf ⟨0, 17857, 12438799999999⟩ qq743
                                                                                let qq2833 := Cash.Proof.leaf ⟨17857, 0, 24877599999999⟩ qq1544
                                                                                have qq2834 := Cash.Proof.mulL _ _ _ _ _ _ qq2830 qq2831 (@Cash.Proof.aj ℝ qq11 qq2832 qq2833)
                                                                                let qq2835 := Cash.Proof.node qq2826 qq2833
                                                                                have qq2836 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2826 qq2833) (@Cash.Proof.aj ℝ qq11 qq2835 qq2827)
                                                                                have qq2837 := @Cash.Proof.aj ℝ qq11 qq2832 (Cash.Proof.node qq2835 qq2827)
                                                                                have qq2838 := Cash.Proof.hadd _ _ _ _ _ qq2829 (Cash.Proof.heqMul _ _ _ qq1556 qq2834) (Cash.Proof.right1 _ _ _ _ _ qq2836 qq2837)
                                                                                have qq2839 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2823 qq2838 (@Cash.Proof.both ℝ _ _ qq2820 qq2832 _ _ _ _
                                                                                  (@Cash.Proof.left0 ℝ _ qq2818 qq2812 qq2832 _ _ (@Cash.Proof.aj ℝ _ qq2818 qq2832) (@Cash.Proof.aj ℝ _ _ qq2812))
                                                                                  (@Cash.Proof.right0 ℝ _ qq2835 qq2827 qq2820 _ _ (@Cash.Proof.aj ℝ _ qq2820 qq2835) (@Cash.Proof.aj ℝ _ _ qq2827)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                have qq2840 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 4975519999⟩) (⟨0, 17857, 4975519999⟩) (@Cash.Proof.epsR ℝ qq11 qq654) rfl
                                                                                have qq2841 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 4975519999⟩) (⟨17857, 0, 4975519999⟩) (@Cash.Proof.epsR ℝ qq11 qq1369) rfl
                                                                                have qq2842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 4975519999⟩) (⟨0, 17857, 4975519999⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                let qq2843 := Cash.Proof.leaf ⟨17857, 0, 4975519999⟩ qq1369
                                                                                let qq2844 := Cash.Proof.leaf ⟨0, 17857, 4975519999⟩ qq226
                                                                                have qq2845 := Cash.Proof.mulL _ _ _ _ _ _ qq2841 qq2842 (@Cash.Proof.aj ℝ qq11 qq2843 qq2844)
                                                                                let qq2846 := Cash.Proof.leaf ⟨0, 17857, 4975519999⟩ qq654
                                                                                have qq2847 := @Cash.Proof.aj ℝ qq11 qq2846 (Cash.Proof.node qq2843 qq2844)
                                                                                have qq2848 := Cash.Proof.heqMul _ _ _ qq1632 (Cash.Proof.mulL _ _ _ _ _ _ qq2840 qq2845 qq2847)
                                                                                have qq2849 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨0, 17857, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq528) rfl
                                                                                have qq2850 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq438) rfl
                                                                                have qq2851 := Cash.Proof.mulL _ _ _ _ _ _ qq2849 qq2850 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2852 := Cash.Proof.leaf ⟨0, 17857, 38211993599999999⟩ qq528
                                                                                let qq2853 := Cash.Proof.leaf ⟨17857, 0, 38211993599999999⟩ qq438
                                                                                let qq2854 := Cash.Proof.node qq2843 qq2853
                                                                                have qq2855 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2843 qq2853) (@Cash.Proof.aj ℝ qq11 qq2854 qq2844)
                                                                                have qq2856 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2846 qq2852) (Cash.Proof.node qq2854 qq2844)
                                                                                have qq2857 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2846 qq2852) qq2855 qq2856
                                                                                let qq2859 := Cash.Proof.node qq2846 qq2832
                                                                                have qq2860 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2832 qq2846) (@Cash.Proof.aj ℝ qq11 qq2818 qq2859)
                                                                                let qq2861 := Cash.Proof.node qq2818 qq2859
                                                                                let qq2862 := Cash.Proof.node qq2812 qq2852
                                                                                have qq2863 := Cash.Proof.both _ _ _ _ _ _ _ qq2860 (@Cash.Proof.aj ℝ qq11 qq2812 qq2852) (@Cash.Proof.aj ℝ qq11 qq2861 qq2862)
                                                                                let qq2864 := Cash.Proof.node qq2820 qq2835
                                                                                let qq2865 := Cash.Proof.node qq2864 qq2854
                                                                                have qq2866 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2864 qq2854) (@Cash.Proof.aj ℝ qq11 qq2865 qq2844)
                                                                                let qq2867 := Cash.Proof.node qq2865 qq2844
                                                                                have qq2868 := Cash.Proof.left0 _ _ _ _ _ qq2866 (@Cash.Proof.aj ℝ qq11 qq2867 qq2827)
                                                                                have qq2869 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2861 qq2862) (Cash.Proof.node qq2867 qq2827)
                                                                                have qq2870 := Cash.Proof.both _ _ _ _ _ _ _ qq2863 qq2868 qq2869
                                                                                have qq2872 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 777424999999⟩) (⟨17857, 0, 777424999999⟩) (@Cash.Proof.epsR ℝ qq11 qq53) rfl
                                                                                have qq2873 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 777424999999⟩) (⟨0, 17857, 388712499999⟩) (@Cash.Proof.epsR ℝ qq11 qq1677) rfl
                                                                                let qq2874 := Cash.Proof.leaf ⟨17857, 0, 777424999999⟩ qq53
                                                                                let qq2875 := Cash.Proof.leaf ⟨0, 17857, 388712499999⟩ qq1677
                                                                                have qq2876 := Cash.Proof.mulL _ _ _ _ _ _ qq2872 qq2873 (@Cash.Proof.aj ℝ qq11 qq2874 qq2875)
                                                                                have qq2877 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1681)) qq2876
                                                                                let qq2878 := Cash.Proof.node qq1697 qq2874
                                                                                have qq2879 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq2874 qq1697) (@Cash.Proof.aj ℝ qq11 qq2878 qq2875)
                                                                                have qq2880 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq2878 qq2875)
                                                                                have qq2881 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq2877 qq1700 (Cash.Proof.right1 _ _ _ _ _ qq2879 qq2880)
                                                                                let qq2882 := Cash.Proof.leaf ⟨17857, 0, 7960831⟩ qq226
                                                                                let qq2883 := Cash.Proof.node qq2874 qq2882
                                                                                have qq2884 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2874 qq2882) (@Cash.Proof.aj ℝ qq11 qq1697 qq2883)
                                                                                let qq2885 := Cash.Proof.leaf ⟨0, 17857, 7960831⟩ qq224
                                                                                let qq2886 := Cash.Proof.node qq1697 qq2883
                                                                                let qq2887 := Cash.Proof.node qq2885 qq2875
                                                                                have qq2888 := Cash.Proof.both _ _ _ _ _ _ _ qq2884 (@Cash.Proof.ajs ℝ qq11 qq2875 qq2885) (@Cash.Proof.aj ℝ qq11 qq2886 qq2887)
                                                                                have qq2889 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq2886 qq2887)
                                                                                have qq2890 := @Cash.Proof.hpos ℝ qq11 (⟨17857, 0, 7960831⟩) rfl
                                                                                have qq2891 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 7960831⟩) (⟨17857, 0, 7960831⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq2892 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 7960831⟩) (⟨0, 17857, 7960831⟩) (@Cash.Proof.epsR ℝ qq11 qq224) rfl
                                                                                have qq2893 := Cash.Proof.mulL _ _ _ _ _ _ qq2891 qq2892 (@Cash.Proof.aj ℝ qq11 qq2882 qq2885)
                                                                                have qq2894 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq2881 (Cash.Proof.hmul _ _ _ _ _ qq1705 qq2890 qq2893)
                                                                                  (Cash.Proof.left1 _ _ _ _ _ qq2888 qq2889)
                                                                                have qq2895 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 777424999999⟩) (⟨0, 17857, 777424999999⟩) (@Cash.Proof.epsR ℝ qq11 qq50) rfl
                                                                                have qq2896 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 777424999999⟩) (⟨17857, 0, 1554849999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1215) rfl
                                                                                let qq2897 := Cash.Proof.leaf ⟨0, 17857, 777424999999⟩ qq50
                                                                                let qq2898 := Cash.Proof.leaf ⟨17857, 0, 1554849999999⟩ qq1215
                                                                                have qq2899 := Cash.Proof.mulL _ _ _ _ _ _ qq2895 qq2896 (@Cash.Proof.aj ℝ qq11 qq2897 qq2898)
                                                                                have qq2900 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 99510399999999⟩) (⟨17857, 0, 99510399999999⟩) (@Cash.Proof.epsR ℝ qq11 qq361) rfl
                                                                                have qq2901 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 99510399999999⟩) (⟨0, 17857, 49755199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1738) rfl
                                                                                let qq2902 := Cash.Proof.leaf ⟨17857, 0, 99510399999999⟩ qq361
                                                                                let qq2903 := Cash.Proof.leaf ⟨0, 17857, 49755199999999⟩ qq1738
                                                                                have qq2904 := Cash.Proof.mulL _ _ _ _ _ _ qq2900 qq2901 (@Cash.Proof.aj ℝ qq11 qq2902 qq2903)
                                                                                have qq2905 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1742)) qq2904
                                                                                let qq2906 := Cash.Proof.node qq2898 qq2902
                                                                                have qq2907 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2898 qq2902) (@Cash.Proof.aj ℝ qq11 qq2906 qq2903)
                                                                                have qq2908 := @Cash.Proof.aj ℝ qq11 qq2897 (Cash.Proof.node qq2906 qq2903)
                                                                                have qq2909 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1731 qq2899) qq2905 (Cash.Proof.left1 _ _ _ _ _ qq2907 qq2908)
                                                                                have qq2910 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 621939999⟩) (⟨0, 17857, 621939999⟩) (@Cash.Proof.epsR ℝ qq11 qq380) rfl
                                                                                have qq2911 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 621939999⟩) (⟨17857, 0, 1243879999⟩) (@Cash.Proof.epsR ℝ qq11 qq798) rfl
                                                                                let qq2912 := Cash.Proof.leaf ⟨0, 17857, 621939999⟩ qq380
                                                                                let qq2913 := Cash.Proof.leaf ⟨17857, 0, 1243879999⟩ qq798
                                                                                have qq2914 := Cash.Proof.mulL _ _ _ _ _ _ qq2910 qq2911 (@Cash.Proof.aj ℝ qq11 qq2912 qq2913)
                                                                                let qq2915 := Cash.Proof.node qq2906 qq2913
                                                                                have qq2916 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2906 qq2913) (@Cash.Proof.aj ℝ qq11 qq2915 qq2903)
                                                                                let qq2917 := Cash.Proof.node qq2897 qq2912
                                                                                have qq2918 := @Cash.Proof.aj ℝ qq11 qq2917 (Cash.Proof.node qq2915 qq2903)
                                                                                have qq2919 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2897 qq2912) qq2916 qq2918
                                                                                have qq2920 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2909 (Cash.Proof.heqMul _ _ _ qq1762 qq2914) qq2919
                                                                                have qq2921 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 39804159999⟩) (⟨17857, 0, 39804159999⟩) (@Cash.Proof.epsR ℝ qq11 qq1774) rfl
                                                                                have qq2922 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 39804159999⟩) (⟨0, 17857, 19902079999⟩) (@Cash.Proof.epsR ℝ qq11 qq1771) rfl
                                                                                let qq2923 := Cash.Proof.leaf ⟨17857, 0, 39804159999⟩ qq1774
                                                                                let qq2924 := Cash.Proof.leaf ⟨0, 17857, 19902079999⟩ qq1771
                                                                                have qq2925 := Cash.Proof.mulL _ _ _ _ _ _ qq2921 qq2922 (@Cash.Proof.aj ℝ qq11 qq2923 qq2924)
                                                                                have qq2926 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1777)) qq2925
                                                                                let qq2927 := Cash.Proof.node qq2915 qq2923
                                                                                let qq2928 := Cash.Proof.node qq2903 qq2924
                                                                                have qq2929 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2915 qq2923) (@Cash.Proof.aj ℝ qq11 qq2903 qq2924) (@Cash.Proof.aj ℝ qq11 qq2927 qq2928)
                                                                                have qq2930 := @Cash.Proof.aj ℝ qq11 qq2917 (Cash.Proof.node qq2927 qq2928)
                                                                                have qq2931 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2920 qq2926 (Cash.Proof.left1 _ _ _ _ _ qq2929 qq2930)
                                                                                have qq2932 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 1990207⟩) (⟨17857, 0, 1990207⟩) (@Cash.Proof.epsR ℝ qq11 qq415) rfl
                                                                                have qq2933 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 1990207⟩) (⟨0, 17857, 995103⟩) (@Cash.Proof.epsR ℝ qq11 qq1786) rfl
                                                                                let qq2934 := Cash.Proof.leaf ⟨17857, 0, 1990207⟩ qq415
                                                                                let qq2935 := Cash.Proof.leaf ⟨0, 17857, 995103⟩ qq1786
                                                                                have qq2936 := Cash.Proof.mulL _ _ _ _ _ _ qq2932 qq2933 (@Cash.Proof.aj ℝ qq11 qq2934 qq2935)
                                                                                have qq2937 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1790)) qq2936
                                                                                have qq2938 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 24877599999999⟩) (⟨0, 17857, 24877599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1544) rfl
                                                                                have qq2939 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 24877599999999⟩) (⟨17857, 0, 49755199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1800) rfl
                                                                                have qq2940 := Cash.Proof.mulL _ _ _ _ _ _ qq2938 qq2939 (@Cash.Proof.aj ℝ _ _ _)
                                                                                let qq2941 := Cash.Proof.leaf ⟨17857, 0, 49755199999999⟩ qq1800
                                                                                let qq2942 := Cash.Proof.leaf ⟨0, 17857, 24877599999999⟩ qq1544
                                                                                let qq2943 := Cash.Proof.node qq2934 qq2941
                                                                                have qq2944 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2934 qq2941) (@Cash.Proof.aj ℝ qq11 qq2942 qq2943)
                                                                                have qq2945 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2942 qq2943) qq2935
                                                                                have qq2946 := Cash.Proof.hadd _ _ _ _ _ qq2937 (Cash.Proof.heqMul _ _ _ qq1811 qq2940) (Cash.Proof.left0 _ _ _ _ _ qq2944 qq2945)
                                                                                let qq2947 := Cash.Proof.node qq2927 qq2943
                                                                                have qq2948 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2927 qq2943) (@Cash.Proof.aj ℝ qq11 qq2942 qq2947)
                                                                                let qq2949 := Cash.Proof.node qq2942 qq2947
                                                                                let qq2950 := Cash.Proof.node qq2935 qq2928
                                                                                have qq2951 := Cash.Proof.both _ _ _ _ _ _ _ qq2948 (@Cash.Proof.ajs ℝ qq11 qq2928 qq2935) (@Cash.Proof.aj ℝ qq11 qq2949 qq2950)
                                                                                have qq2952 := @Cash.Proof.aj ℝ qq11 qq2917 (Cash.Proof.node qq2949 qq2950)
                                                                                have qq2953 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2931 qq2946 (Cash.Proof.left1 _ _ _ _ _ qq2951 qq2952)
                                                                                let qq2954 := Cash.Proof.node qq2942 qq1697
                                                                                let qq2955 := Cash.Proof.node qq2883 qq2947
                                                                                have qq2956 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq1697 qq2942) (@Cash.Proof.aj ℝ qq11 qq2883 qq2947) (@Cash.Proof.aj ℝ qq11 qq2954 qq2955)
                                                                                let qq2957 := Cash.Proof.node qq2885 qq2935
                                                                                have qq2958 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2885 qq2935) (@Cash.Proof.aj ℝ qq11 qq2957 qq2928)
                                                                                let qq2959 := Cash.Proof.node qq2957 qq2928
                                                                                have qq2960 := Cash.Proof.left0 _ _ _ _ _ qq2958 (@Cash.Proof.aj ℝ qq11 qq2959 qq2875)
                                                                                let qq2961 := Cash.Proof.node qq2954 qq2955
                                                                                let qq2962 := Cash.Proof.node qq2959 qq2875
                                                                                have qq2963 := Cash.Proof.both _ _ _ _ _ _ _ qq2956 qq2960 (@Cash.Proof.aj ℝ qq11 qq2961 qq2962)
                                                                                have qq2964 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq2917
                                                                                let qq2965 := Cash.Proof.node qq2917 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2966 := @Cash.Proof.aj ℝ qq11 qq2965 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2967 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2965 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq2961 qq2962)
                                                                                have qq2968 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2964 qq2966) qq2963 qq2967
                                                                                have qq2969 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2894 qq2953 qq2968
                                                                                have qq2970 := @Cash.Proof.aj ℝ qq11 qq2818 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2971 := Cash.Proof.node qq2818 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2972 := Cash.Proof.left0 _ _ _ _ _ qq2970 (@Cash.Proof.aj ℝ qq11 qq2971 qq2859)
                                                                                let qq2973 := Cash.Proof.node qq2971 qq2859
                                                                                have qq2974 := Cash.Proof.right1 _ _ _ _ _ qq2972 (@Cash.Proof.aj ℝ qq11 qq2917 qq2973)
                                                                                have qq2975 := @Cash.Proof.aj ℝ qq11 qq2852 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq2976 := Cash.Proof.node qq2852 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq2977 := Cash.Proof.left1 _ _ _ _ _ qq2975 (@Cash.Proof.aj ℝ qq11 qq2812 qq2976)
                                                                                have qq2978 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2917 qq2973) (Cash.Proof.node qq2812 qq2976)
                                                                                have qq2979 := Cash.Proof.both _ _ _ _ _ _ _ qq2974 qq2977 qq2978
                                                                                have qq2980 := @Cash.Proof.cLeaf ℝ qq11 qq1544 (⟨17857, 0, 24877599999999⟩) (⟨0, 17857, 24877599999999⟩) rfl
                                                                                have qq2981 := @Cash.Proof.left1 ℝ _ qq2826 qq2833 qq2942 Cash.Proof.z qq2826 qq2980 (@Cash.Proof.azr ℝ qq11 qq2826)
                                                                                let qq2982 := Cash.Proof.node qq2826 qq1697
                                                                                have qq2983 := @Cash.Proof.right0 ℝ _ qq2942 qq1697 qq2835 qq2826 qq2982 qq2981 (@Cash.Proof.aj ℝ qq11 qq2826 qq1697)
                                                                                have qq2984 := Cash.Proof.left1 _ _ _ _ _ qq2983 (@Cash.Proof.aj ℝ qq11 qq2820 qq2982)
                                                                                let qq2985 := Cash.Proof.node qq2820 qq2982
                                                                                have qq2986 := Cash.Proof.left0 _ _ _ _ _ qq2984 (@Cash.Proof.aj ℝ qq11 qq2985 qq2854)
                                                                                have qq2987 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨0, 17857, 4975519999⟩) (⟨17857, 0, 7960831⟩) (⟨696423, 0, 310969999⟩) rfl
                                                                                let qq2988 := Cash.Proof.leaf ⟨696423, 0, 310969999⟩ qq226
                                                                                have qq2989 := Cash.Proof.right1 _ _ _ _ _ qq2987 (@Cash.Proof.aj ℝ qq11 qq2874 qq2988)
                                                                                let qq2990 := Cash.Proof.node qq2874 qq2988
                                                                                have qq2991 := Cash.Proof.right0 _ _ _ _ _ qq2989 (@Cash.Proof.aj ℝ qq11 qq2990 qq2947)
                                                                                let qq2992 := Cash.Proof.node qq2985 qq2854
                                                                                let qq2993 := Cash.Proof.node qq2990 qq2947
                                                                                have qq2994 := Cash.Proof.both _ _ _ _ _ _ _ qq2986 qq2991 (@Cash.Proof.aj ℝ qq11 qq2992 qq2993)
                                                                                let qq2995 := Cash.Proof.node qq2827 qq2928
                                                                                have qq2996 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2827 qq2928) (@Cash.Proof.aj ℝ qq11 qq2957 qq2995)
                                                                                let qq2997 := Cash.Proof.node qq2957 qq2995
                                                                                have qq2998 := Cash.Proof.right0 _ _ _ _ _ qq2996 (@Cash.Proof.aj ℝ qq11 qq2997 qq2875)
                                                                                have qq2999 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2992 qq2993) (Cash.Proof.node qq2997 qq2875)
                                                                                have qq3000 := Cash.Proof.both _ _ _ _ _ _ _ qq2994 qq2998 qq2999
                                                                                have qq3001 := Cash.Proof.both _ _ _ _ _ _ _ qq2979 qq3000 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3003 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 497551⟩) (⟨0, 17857, 497551⟩) (@Cash.Proof.epsR ℝ qq11 qq1252) rfl
                                                                                have qq3004 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 497551⟩) (⟨17857, 0, 995103⟩) (@Cash.Proof.epsR ℝ qq11 qq1786) rfl
                                                                                let qq3005 := Cash.Proof.leaf ⟨0, 17857, 497551⟩ qq1252
                                                                                let qq3006 := Cash.Proof.leaf ⟨17857, 0, 995103⟩ qq1786
                                                                                have qq3007 := Cash.Proof.mulL _ _ _ _ _ _ qq3003 qq3004 (@Cash.Proof.aj ℝ qq11 qq3005 qq3006)
                                                                                have qq3008 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 12737331199999999⟩) (⟨0, 17857, 12737331199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq528) rfl
                                                                                have qq3009 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 12737331199999999⟩) (⟨17857, 0, 6368665599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1903) rfl
                                                                                let qq3010 := Cash.Proof.leaf ⟨0, 17857, 12737331199999999⟩ qq528
                                                                                let qq3011 := Cash.Proof.leaf ⟨17857, 0, 6368665599999999⟩ qq1903
                                                                                have qq3012 := Cash.Proof.mulL _ _ _ _ _ _ qq3008 qq3009 (@Cash.Proof.aj ℝ qq11 qq3010 qq3011)
                                                                                have qq3013 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1941)) qq3012
                                                                                let qq3014 := Cash.Proof.node qq3005 qq3010
                                                                                have qq3015 := @Cash.Proof.aj ℝ qq11 qq3014 (Cash.Proof.node qq3006 qq3011)
                                                                                have qq3016 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3005 qq3010) (@Cash.Proof.aj ℝ qq11 qq3006 qq3011) qq3015
                                                                                have qq3017 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1932 qq3007) qq3013 qq3016
                                                                                have qq3018 := @Cash.Proof.cLeaf ℝ qq11 qq1903 (⟨0, 17857, 6368665599999999⟩) (⟨17857, 0, 6368665599999999⟩) rfl
                                                                                have qq3019 := @Cash.Proof.right1 ℝ _ qq3006 qq3011 (Cash.Proof.leaf ⟨0, 17857, 6368665599999999⟩ qq1903) Cash.Proof.z qq3006 qq3018
                                                                                  (@Cash.Proof.azr ℝ qq11 qq3006)
                                                                                let qq3020 := Cash.Proof.leaf ⟨17857, 0, 3184332799999999⟩ qq1284
                                                                                have qq3021 := Cash.Proof.left1 _ _ _ _ _ qq3019 (@Cash.Proof.aj ℝ qq11 qq3020 qq3006)
                                                                                let qq3022 := Cash.Proof.node qq3020 qq3006
                                                                                have qq3023 := Cash.Proof.right1 _ _ _ _ _ qq3021 (@Cash.Proof.aj ℝ qq11 qq3014 qq3022)
                                                                                have qq3024 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 3184332799999999⟩) (⟨17857, 0, 3184332799999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1284) rfl
                                                                                have qq3025 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 3184332799999999⟩) (⟨0, 17857, 6368665599999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1903) rfl
                                                                                have qq3026 := @Cash.Proof.aj ℝ qq11 qq3020 (Cash.Proof.leaf ⟨0, 17857, 6368665599999999⟩ qq1903)
                                                                                have qq3027 := Cash.Proof.heqMul _ _ _ qq1914 (Cash.Proof.mulL _ _ _ _ _ _ qq3024 qq3025 qq3026)
                                                                                have qq3028 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq3027 qq3017 qq3023
                                                                                have qq3029 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 3980415⟩) (⟨0, 17857, 3980415⟩) (@Cash.Proof.epsR ℝ qq11 qq418) rfl
                                                                                have qq3030 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 3980415⟩) (⟨17857, 0, 7960831⟩) (@Cash.Proof.epsR ℝ qq11 qq224) rfl
                                                                                let qq3031 := Cash.Proof.leaf ⟨0, 17857, 3980415⟩ qq418
                                                                                let qq3032 := Cash.Proof.leaf ⟨17857, 0, 7960831⟩ qq224
                                                                                have qq3033 := Cash.Proof.mulL _ _ _ _ _ _ qq3029 qq3030 (@Cash.Proof.aj ℝ qq11 qq3031 qq3032)
                                                                                let qq3034 := Cash.Proof.node qq3032 qq3022
                                                                                have qq3035 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq3031 qq3014) qq3034
                                                                                have qq3036 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3031 qq3014) (@Cash.Proof.aj ℝ qq11 qq3032 qq3022) qq3035
                                                                                have qq3037 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1894 qq3033) qq3028 qq3036
                                                                                have qq3038 := @Cash.Proof.hpos ℝ qq11 (⟨17857, 0, 79608319999⟩) rfl
                                                                                have qq3039 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 79608319999⟩) (⟨17857, 0, 79608319999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq3040 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 79608319999⟩) (⟨0, 17857, 79608319999⟩) (@Cash.Proof.epsR ℝ qq11 qq323) rfl
                                                                                have qq3041 := Cash.Proof.mulL _ _ _ _ _ _ qq3039 qq3040 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3042 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 796083199999999⟩) (⟨17857, 0, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1019) rfl
                                                                                have qq3043 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1002) rfl
                                                                                let qq3044 := Cash.Proof.leaf ⟨17857, 0, 796083199999999⟩ qq1019
                                                                                let qq3045 := Cash.Proof.leaf ⟨0, 17857, 796083199999999⟩ qq1002
                                                                                have qq3046 := Cash.Proof.mulL _ _ _ _ _ _ qq3042 qq3043 (@Cash.Proof.aj ℝ qq11 qq3044 qq3045)
                                                                                let qq3047 := Cash.Proof.leaf ⟨17857, 0, 79608319999⟩ qq56
                                                                                let qq3048 := Cash.Proof.node qq3047 qq3045
                                                                                let qq3049 := Cash.Proof.leaf ⟨0, 17857, 79608319999⟩ qq323
                                                                                have qq3050 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3047 qq3045) (@Cash.Proof.aj ℝ qq11 qq3048 qq3049)
                                                                                have qq3051 := @Cash.Proof.aj ℝ qq11 qq3044 (Cash.Proof.node qq3048 qq3049)
                                                                                have qq3052 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1958 qq3038 qq3041)
                                                                                  (Cash.Proof.hmul _ _ _ _ _ qq1966 qq2566 qq3046) (Cash.Proof.right1 _ _ _ _ _ qq3050 qq3051)
                                                                                have qq3053 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 49755199999999⟩) (⟨0, 17857, 49755199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1800) rfl
                                                                                have qq3054 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 49755199999999⟩) (⟨0, 17857, 49755199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq3055 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 49755199999999⟩) (⟨17857, 0, 49755199999999⟩) (@Cash.Proof.epsR ℝ qq11 qq1738) rfl
                                                                                let qq3056 := Cash.Proof.leaf ⟨0, 17857, 49755199999999⟩ qq56
                                                                                let qq3057 := Cash.Proof.leaf ⟨17857, 0, 49755199999999⟩ qq1738
                                                                                have qq3058 := Cash.Proof.mulL _ _ _ _ _ _ qq3054 qq3055 (@Cash.Proof.aj ℝ qq11 qq3056 qq3057)
                                                                                let qq3059 := Cash.Proof.leaf ⟨0, 17857, 49755199999999⟩ qq1800
                                                                                have qq3060 := @Cash.Proof.aj ℝ qq11 qq3059 (Cash.Proof.node qq3056 qq3057)
                                                                                have qq3061 := Cash.Proof.heqMul _ _ _ qq1986 (Cash.Proof.mulL _ _ _ _ _ _ qq3053 qq3058 qq3060)
                                                                                let qq3062 := Cash.Proof.leaf ⟨17857, 0, 19902079999⟩ qq1771
                                                                                let qq3063 := Cash.Proof.node qq3057 qq3062
                                                                                have qq3064 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3057 qq3062) (@Cash.Proof.aj ℝ qq11 qq3056 qq3063)
                                                                                let qq3065 := Cash.Proof.node qq3056 qq3063
                                                                                have qq3066 := Cash.Proof.left1 _ _ _ _ _ qq3064 (@Cash.Proof.aj ℝ qq11 qq3059 qq3065)
                                                                                let qq3067 := Cash.Proof.leaf ⟨0, 17857, 9951039999⟩ qq1372
                                                                                have qq3068 := @Cash.Proof.aj ℝ qq11 qq3067 (Cash.Proof.node qq3059 qq3065)
                                                                                have qq3069 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 9951039999⟩) (⟨0, 17857, 9951039999⟩) (@Cash.Proof.epsR ℝ qq11 qq1372) rfl
                                                                                have qq3070 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 9951039999⟩) (⟨17857, 0, 19902079999⟩) (@Cash.Proof.epsR ℝ qq11 qq1771) rfl
                                                                                have qq3071 := @Cash.Proof.mulL ℝ _ qq1373 qq2005 (Cash.Proof.leaf ⟨0, 17857, 9951039999⟩ Cash.Proof.eps) qq3067 qq3062
                                                                                  (Cash.Proof.node qq3067 qq3062) qq3069 qq3070 (@Cash.Proof.aj ℝ qq11 qq3067 qq3062)
                                                                                have qq3072 := Cash.Proof.hadd _ _ _ _ _ qq3061 (Cash.Proof.heqMul _ _ _ qq2008 qq3071) (Cash.Proof.right1 _ _ _ _ _ qq3066 qq3068)
                                                                                have qq3073 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨17857, 0, 79608319999⟩) (⟨0, 17857, 49755199999999⟩) (⟨696423, 0, 3109699999999⟩) rfl
                                                                                let qq3074 := Cash.Proof.leaf ⟨696423, 0, 3109699999999⟩ qq56
                                                                                have qq3075 := Cash.Proof.left0 _ _ _ _ _ qq3073 (@Cash.Proof.aj ℝ qq11 qq3074 qq3045)
                                                                                let qq3076 := Cash.Proof.node qq3074 qq3045
                                                                                have qq3077 := Cash.Proof.right0 _ _ _ _ _ qq3075 (@Cash.Proof.aj ℝ qq11 qq3076 qq3063)
                                                                                let qq3078 := Cash.Proof.node qq3076 qq3063
                                                                                have qq3079 := Cash.Proof.left0 _ _ _ _ _ qq3077 (@Cash.Proof.aj ℝ qq11 qq3078 qq3049)
                                                                                let qq3080 := Cash.Proof.node qq3044 qq3059
                                                                                let qq3081 := Cash.Proof.node qq3078 qq3049
                                                                                have qq3082 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3044 qq3059) qq3079 (@Cash.Proof.aj ℝ qq11 qq3080 qq3081)
                                                                                have qq3083 := @Cash.Proof.aj ℝ qq11 qq3067 (Cash.Proof.node qq3080 qq3081)
                                                                                have qq3084 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq3052 qq3072 (Cash.Proof.right1 _ _ _ _ _ qq3082 qq3083)
                                                                                let qq3085 := Cash.Proof.node qq3010 qq3067
                                                                                have qq3086 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3010 qq3067) (@Cash.Proof.aj ℝ qq11 qq3005 qq3085)
                                                                                let qq3087 := Cash.Proof.node qq3005 qq3085
                                                                                have qq3088 := Cash.Proof.left1 _ _ _ _ _ qq3086 (@Cash.Proof.aj ℝ qq11 qq3031 qq3087)
                                                                                let qq3089 := Cash.Proof.node qq3034 qq3078
                                                                                have qq3090 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3034 qq3078) (@Cash.Proof.aj ℝ qq11 qq3089 qq3049)
                                                                                let qq3091 := Cash.Proof.node qq3089 qq3049
                                                                                have qq3092 := Cash.Proof.right1 _ _ _ _ _ qq3090 (@Cash.Proof.aj ℝ qq11 qq3080 qq3091)
                                                                                have qq3093 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq3031 qq3087) (Cash.Proof.node qq3080 qq3091)
                                                                                have qq3094 := Cash.Proof.both _ _ _ _ _ _ _ qq3088 qq3092 qq3093
                                                                                have qq3095 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq3037 qq3084 qq3094
                                                                                have qq3096 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 3109699999999⟩) (⟨0, 17857, 3109699999999⟩) (@Cash.Proof.epsR ℝ qq11 qq679) rfl
                                                                                have qq3097 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 3109699999999⟩) (⟨0, 17857, 3109699999999⟩) (@Cash.Proof.epsR ℝ qq11 qq56) rfl
                                                                                have qq3098 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 3109699999999⟩) (⟨17857, 0, 3109699999999⟩) (@Cash.Proof.epsR ℝ qq11 qq860) rfl
                                                                                let qq3099 := Cash.Proof.leaf ⟨0, 17857, 3109699999999⟩ qq56
                                                                                let qq3100 := Cash.Proof.leaf ⟨17857, 0, 3109699999999⟩ qq860
                                                                                have qq3101 := Cash.Proof.mulL _ _ _ _ _ _ qq3097 qq3098 (@Cash.Proof.aj ℝ qq11 qq3099 qq3100)
                                                                                let qq3102 := Cash.Proof.leaf ⟨0, 17857, 3109699999999⟩ qq679
                                                                                have qq3103 := @Cash.Proof.aj ℝ qq11 qq3102 (Cash.Proof.node qq3099 qq3100)
                                                                                have qq3104 := Cash.Proof.heqMul _ _ _ qq2110 (Cash.Proof.mulL _ _ _ _ _ _ qq3096 qq3101 qq3103)
                                                                                let qq3105 := Cash.Proof.leaf ⟨17857, 0, 19435624⟩ qq784
                                                                                let qq3106 := Cash.Proof.node qq3100 qq3105
                                                                                have qq3107 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3100 qq3105) (@Cash.Proof.aj ℝ qq11 qq3099 qq3106)
                                                                                let qq3108 := Cash.Proof.leaf ⟨0, 35714, 19435624⟩ qq226
                                                                                let qq3109 := Cash.Proof.node qq3099 qq3106
                                                                                have qq3110 := Cash.Proof.right1 _ _ _ _ _ qq3107 (@Cash.Proof.aj ℝ qq11 qq3108 qq3109)
                                                                                have qq3111 := @Cash.Proof.aj ℝ qq11 qq3102 (Cash.Proof.node qq3108 qq3109)
                                                                                have qq3112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 35714, 19435624⟩) (⟨0, 35714, 19435624⟩) (@Cash.Proof.epsR ℝ qq11 qq226) rfl
                                                                                have qq3113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 35714, 19435624⟩) (⟨17857, 0, 19435624⟩) (@Cash.Proof.epsR ℝ qq11 qq784) rfl
                                                                                have qq3114 := @Cash.Proof.mulL ℝ _ qq227 qq2129 (Cash.Proof.leaf ⟨0, 35714, 19435624⟩ Cash.Proof.eps) qq3108 qq3105
                                                                                  (Cash.Proof.node qq3108 qq3105) qq3112 qq3113 (@Cash.Proof.aj ℝ qq11 qq3108 qq3105)
                                                                                have qq3115 := Cash.Proof.hadd _ _ _ _ _ qq3104 (Cash.Proof.heqMul _ _ _ qq2132 qq3114) (Cash.Proof.left1 _ _ _ _ _ qq3110 qq3111)
                                                                                let qq3116 := Cash.Proof.leaf ⟨0, 17857, 39804159999⟩ qq1774
                                                                                let qq3117 := Cash.Proof.leaf ⟨17857, 0, 79608319999⟩ qq323
                                                                                let qq3118 := Cash.Proof.node qq3117 qq3106
                                                                                have qq3119 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3117 qq3106) (@Cash.Proof.aj ℝ qq11 qq3099 qq3118)
                                                                                let qq3120 := Cash.Proof.node qq3108 qq3116
                                                                                let qq3121 := Cash.Proof.node qq3099 qq3118
                                                                                have qq3122 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq3116 qq3108) qq3119 (@Cash.Proof.aj ℝ qq11 qq3120 qq3121)
                                                                                have qq3123 := @Cash.Proof.aj ℝ qq11 qq3102 (Cash.Proof.node qq3120 qq3121)
                                                                                have qq3124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 39804159999⟩) (⟨0, 17857, 39804159999⟩) (@Cash.Proof.epsR ℝ qq11 qq1774) rfl
                                                                                have qq3125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 39804159999⟩) (⟨17857, 0, 79608319999⟩) (@Cash.Proof.epsR ℝ qq11 qq323) rfl
                                                                                have qq3126 := @Cash.Proof.mulL ℝ _ qq1775 qq2088 (Cash.Proof.leaf ⟨0, 17857, 39804159999⟩ Cash.Proof.eps) qq3116 qq3117
                                                                                  (Cash.Proof.node qq3116 qq3117) qq3124 qq3125 (@Cash.Proof.aj ℝ qq11 qq3116 qq3117)
                                                                                have qq3127 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2091 qq3126) qq3115 (Cash.Proof.right1 _ _ _ _ _ qq3122 qq3123)
                                                                                let qq3128 := Cash.Proof.leaf ⟨0, 17857, 194356249999⟩ qq1531
                                                                                let qq3129 := Cash.Proof.leaf ⟨17857, 0, 388712499999⟩ qq1677
                                                                                let qq3130 := Cash.Proof.node qq3129 qq3118
                                                                                have qq3131 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3129 qq3118) (@Cash.Proof.aj ℝ qq11 qq3099 qq3130)
                                                                                let qq3132 := Cash.Proof.node qq3128 qq3120
                                                                                let qq3133 := Cash.Proof.node qq3099 qq3130
                                                                                have qq3134 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3128 qq3120) qq3131 (@Cash.Proof.aj ℝ qq11 qq3132 qq3133)
                                                                                have qq3135 := @Cash.Proof.aj ℝ qq11 qq3102 (Cash.Proof.node qq3132 qq3133)
                                                                                have qq3136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 194356249999⟩) (⟨0, 17857, 194356249999⟩) (@Cash.Proof.epsR ℝ qq11 qq1531) rfl
                                                                                have qq3137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 194356249999⟩) (⟨17857, 0, 388712499999⟩) (@Cash.Proof.epsR ℝ qq11 qq1677) rfl
                                                                                have qq3138 := @Cash.Proof.mulL ℝ _ qq1532 qq2069 (Cash.Proof.leaf ⟨0, 17857, 194356249999⟩ Cash.Proof.eps) qq3128 qq3129
                                                                                  (Cash.Proof.node qq3128 qq3129) qq3136 qq3137 (@Cash.Proof.aj ℝ qq11 qq3128 qq3129)
                                                                                have qq3139 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2072 qq3138) qq3127 (Cash.Proof.right1 _ _ _ _ _ qq3134 qq3135)
                                                                                have qq3140 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨696423, 0, 3109699999999⟩) (⟨0, 17857, 3109699999999⟩) (⟨339283, 0, 1554849999999⟩) rfl
                                                                                let qq3141 := Cash.Proof.leaf ⟨339283, 0, 1554849999999⟩ qq56
                                                                                have qq3142 := Cash.Proof.left0 _ _ _ _ _ qq3140 (@Cash.Proof.aj ℝ qq11 qq3141 qq3045)
                                                                                let qq3143 := Cash.Proof.node qq3141 qq3045
                                                                                have qq3144 := Cash.Proof.left0 _ _ _ _ _ qq3142 (@Cash.Proof.aj ℝ qq11 qq3143 qq3063)
                                                                                let qq3145 := Cash.Proof.node qq3143 qq3063
                                                                                have qq3146 := Cash.Proof.left1 _ _ _ _ _ qq3144 (@Cash.Proof.aj ℝ qq11 qq3034 qq3145)
                                                                                have qq3147 := @Cash.Proof.cLeaf ℝ qq11 qq323 (⟨0, 17857, 79608319999⟩) (⟨17857, 0, 79608319999⟩) rfl
                                                                                have qq3148 := @Cash.Proof.right0 ℝ _ qq3117 qq3106 qq3049 Cash.Proof.z qq3106 qq3147 (@Cash.Proof.azl ℝ qq11 qq3106)
                                                                                let qq3149 := Cash.Proof.node qq3129 qq3106
                                                                                have qq3150 := @Cash.Proof.right1 ℝ _ qq3129 qq3118 qq3049 qq3106 qq3149 qq3148 (@Cash.Proof.aj ℝ qq11 qq3129 qq3106)
                                                                                let qq3151 := Cash.Proof.node qq3034 qq3145
                                                                                have qq3152 := Cash.Proof.both _ _ _ _ _ _ _ qq3146 qq3150 (@Cash.Proof.aj ℝ qq11 qq3151 qq3149)
                                                                                let qq3153 := Cash.Proof.node qq3116 qq3059
                                                                                have qq3154 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq11 qq3059 qq3116) (@Cash.Proof.aj ℝ qq11 qq3108 qq3153)
                                                                                let qq3155 := Cash.Proof.node qq3044 qq3128
                                                                                let qq3156 := Cash.Proof.node qq3108 qq3153
                                                                                have qq3157 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3044 qq3128) qq3154 (@Cash.Proof.aj ℝ qq11 qq3155 qq3156)
                                                                                let qq3158 := Cash.Proof.node qq3155 qq3156
                                                                                let qq3159 := Cash.Proof.node qq3151 qq3149
                                                                                have qq3160 := Cash.Proof.both _ _ _ _ _ _ _ qq3157 qq3152 (@Cash.Proof.aj ℝ qq11 qq3158 qq3159)
                                                                                let qq3161 := Cash.Proof.node qq3031 qq3102
                                                                                have qq3162 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq3031 qq3102) (@Cash.Proof.aj ℝ qq11 qq3161 qq3087)
                                                                                have qq3163 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq3161 qq3087) (Cash.Proof.node qq3158 qq3159)
                                                                                have qq3164 := Cash.Proof.both _ _ _ _ _ _ _ qq3162 qq3160 qq3163
                                                                                have qq3165 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq3095 qq3139 qq3164
                                                                                have qq3166 := @Cash.Proof.ajs ℝ qq11 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq3031
                                                                                let qq3167 := Cash.Proof.node qq3031 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq3168 := Cash.Proof.left1 _ _ _ _ _ qq3166 (@Cash.Proof.aj ℝ qq11 qq2818 qq3167)
                                                                                let qq3169 := Cash.Proof.node qq2846 qq3102
                                                                                have qq3170 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq11 qq2846 qq3102) (@Cash.Proof.aj ℝ qq11 qq3169 qq2832)
                                                                                let qq3171 := Cash.Proof.node qq2818 qq3167
                                                                                let qq3172 := Cash.Proof.node qq3169 qq2832
                                                                                have qq3173 := Cash.Proof.both _ _ _ _ _ _ _ qq3168 qq3170 (@Cash.Proof.aj ℝ qq11 qq3171 qq3172)
                                                                                have qq3174 := @Cash.Proof.aj ℝ qq11 qq2917 (Cash.Proof.node qq3171 qq3172)
                                                                                have qq3175 := @Cash.Proof.aLeaf ℝ qq11 qq528 (⟨0, 17857, 38211993599999999⟩) (⟨0, 17857, 12737331199999999⟩) (⟨0, 17857, 9552998399999999⟩) rfl
                                                                                let qq3176 := Cash.Proof.leaf ⟨0, 17857, 9552998399999999⟩ qq528
                                                                                have qq3177 := @Cash.Proof.aj ℝ qq11 qq3176 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                let qq3178 := Cash.Proof.node qq3176 (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                                have qq3179 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq3175 qq3177) (@Cash.Proof.aj ℝ qq11 qq3178 qq3067)
                                                                                let qq3180 := Cash.Proof.node qq3178 qq3067
                                                                                have qq3181 := Cash.Proof.right1 _ _ _ _ _ qq3179 (@Cash.Proof.aj ℝ qq11 qq3005 qq3180)
                                                                                have qq3182 := @Cash.Proof.aj ℝ qq11 qq2812 (Cash.Proof.node qq3005 qq3180)
                                                                                have qq3183 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq3173 qq3174) (Cash.Proof.left1 _ _ _ _ _ qq3181 qq3182) (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3184 := @Cash.Proof.cLeaf ℝ qq11 qq1019 (⟨0, 17857, 796083199999999⟩) (⟨17857, 0, 796083199999999⟩) rfl
                                                                                have qq3185 := @Cash.Proof.left0 ℝ _ qq2813 qq2819 qq3044 Cash.Proof.z qq2819 qq3184 (@Cash.Proof.azl ℝ qq11 qq2819)
                                                                                have qq3186 := @Cash.Proof.cLeaf ℝ qq11 qq1531 (⟨17857, 0, 194356249999⟩) (⟨0, 17857, 194356249999⟩) rfl
                                                                                have qq3187 := @Cash.Proof.left0 ℝ _ qq2826 qq1697 qq3128 Cash.Proof.z qq1697 qq3186 (@Cash.Proof.azl ℝ qq11 qq1697)
                                                                                have qq3188 := @Cash.Proof.both ℝ _ qq2820 qq2982 qq3044 qq3128 qq2819 qq1697 (Cash.Proof.node qq2819 qq1697) qq3185 qq3187
                                                                                  (@Cash.Proof.aj ℝ qq11 qq2819 qq1697)
                                                                                have qq3189 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2819 qq1697) qq2854
                                                                                have qq3190 := @Cash.Proof.aLeaf ℝ qq11 qq226 (⟨696423, 0, 310969999⟩) (⟨0, 35714, 19435624⟩) (⟨124999, 0, 310969999⟩) rfl
                                                                                let qq3191 := Cash.Proof.leaf ⟨124999, 0, 310969999⟩ qq226
                                                                                have qq3192 := Cash.Proof.left1 _ _ _ _ _ qq3190 (@Cash.Proof.aj ℝ qq11 qq2874 qq3191)
                                                                                have qq3193 := @Cash.Proof.cLeaf ℝ qq11 qq1774 (⟨17857, 0, 39804159999⟩) (⟨0, 17857, 39804159999⟩) rfl
                                                                                have qq3194 := @Cash.Proof.left1 ℝ _ qq2915 qq2923 qq3116 Cash.Proof.z qq2915 qq3193 (@Cash.Proof.azr ℝ qq11 qq2915)
                                                                                have qq3195 := @Cash.Proof.cLeaf ℝ qq11 qq1800 (⟨17857, 0, 49755199999999⟩) (⟨0, 17857, 49755199999999⟩) rfl
                                                                                have qq3196 := @Cash.Proof.left1 ℝ _ qq2934 qq2941 qq3059 Cash.Proof.z qq2934 qq3195 (@Cash.Proof.azr ℝ qq11 qq2934)
                                                                                have qq3197 := @Cash.Proof.both ℝ _ qq2927 qq2943 qq3116 qq3059 qq2915 qq2934 (Cash.Proof.node qq2915 qq2934) qq3194 qq3196
                                                                                  (@Cash.Proof.aj ℝ qq11 qq2915 qq2934)
                                                                                have qq3198 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq2874 qq3191) (Cash.Proof.node qq2915 qq2934)
                                                                                have qq3199 := Cash.Proof.both _ _ _ _ _ _ _ qq3192 qq3197 qq3198
                                                                                have qq3200 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq3188 qq3189) qq3199 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3201 := @Cash.Proof.cLeaf ℝ qq11 qq224 (⟨0, 17857, 7960831⟩) (⟨17857, 0, 7960831⟩) rfl
                                                                                have qq3202 := @Cash.Proof.cLeaf ℝ qq11 qq1786 (⟨0, 17857, 995103⟩) (⟨17857, 0, 995103⟩) rfl
                                                                                have qq3203 := @Cash.Proof.right1 ℝ _ qq3020 qq3006 qq2935 Cash.Proof.z qq3020 qq3202 (@Cash.Proof.azr ℝ qq11 qq3020)
                                                                                have qq3204 := @Cash.Proof.both ℝ _ qq2885 qq2935 qq3032 qq3022 Cash.Proof.z qq3020 qq3020 qq3201 qq3203 (@Cash.Proof.azl ℝ qq11 qq3020)
                                                                                have qq3205 := @Cash.Proof.cLeaf ℝ qq11 qq1738 (⟨0, 17857, 49755199999999⟩) (⟨17857, 0, 49755199999999⟩) rfl
                                                                                have qq3206 := @Cash.Proof.cLeaf ℝ qq11 qq1771 (⟨0, 17857, 19902079999⟩) (⟨17857, 0, 19902079999⟩) rfl
                                                                                have qq3207 := @Cash.Proof.both ℝ _ qq2903 qq2924 qq3057 qq3062 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3205 qq3206 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3208 := @Cash.Proof.aLeaf ℝ qq11 qq56 (⟨0, 17857, 97178124999⟩) (⟨339283, 0, 1554849999999⟩) (⟨53571, 0, 1554849999999⟩) rfl
                                                                                let qq3209 := Cash.Proof.leaf ⟨53571, 0, 1554849999999⟩ qq56
                                                                                have qq3210 := Cash.Proof.right0 _ _ _ _ _ qq3208 (@Cash.Proof.aj ℝ qq11 qq3209 qq3045)
                                                                                let qq3211 := Cash.Proof.node qq3209 qq3045
                                                                                have qq3212 := Cash.Proof.both _ _ _ _ _ _ _ qq3210 qq3207 (@Cash.Proof.azr ℝ qq11 qq3211)
                                                                                have qq3213 := Cash.Proof.both _ _ _ _ _ _ _ qq3204 qq3212 (@Cash.Proof.aj ℝ qq11 qq3020 qq3211)
                                                                                have qq3214 := @Cash.Proof.cLeaf ℝ qq11 qq1677 (⟨0, 17857, 388712499999⟩) (⟨17857, 0, 388712499999⟩) rfl
                                                                                have qq3215 := @Cash.Proof.right0 ℝ _ qq3129 qq3106 qq2875 Cash.Proof.z qq3106 qq3214 (@Cash.Proof.azl ℝ qq11 qq3106)
                                                                                have qq3216 := @Cash.Proof.aj ℝ qq11 (Cash.Proof.node qq3020 qq3211) qq3106
                                                                                have qq3217 := Cash.Proof.both _ _ _ _ _ _ _ qq3213 qq3215 qq3216
                                                                                have qq3218 := Cash.Proof.both _ _ _ _ _ _ _ qq3200 qq3217 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3219 := Cash.Proof.both _ _ _ _ _ _ _ qq3183 qq3218 (@Cash.Proof.aj ℝ _ _ _)
                                                                                have qq3221 := @Cash.Proof.cLeaf ℝ qq11 qq50 (⟨17857, 0, 777424999999⟩) (⟨0, 17857, 777424999999⟩) rfl
                                                                                have qq3222 := @Cash.Proof.cLeaf ℝ qq11 qq380 (⟨17857, 0, 621939999⟩) (⟨0, 17857, 621939999⟩) rfl
                                                                                have qq3223 := @Cash.Proof.both ℝ _ qq352 qq386 qq2897 qq2912 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3221 qq3222 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3224 := @Cash.Proof.cLeaf ℝ qq11 qq654 (⟨17857, 0, 4975519999⟩) (⟨0, 17857, 4975519999⟩) rfl
                                                                                have qq3225 := @Cash.Proof.cLeaf ℝ qq11 qq679 (⟨17857, 0, 3109699999999⟩) (⟨0, 17857, 3109699999999⟩) rfl
                                                                                have qq3226 := @Cash.Proof.both ℝ _ qq2353 qq2365 qq2846 qq3102 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3224 qq3225 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3227 := @Cash.Proof.cLeaf ℝ qq11 qq743 (⟨17857, 0, 12438799999999⟩) (⟨0, 17857, 12438799999999⟩) rfl
                                                                                have qq3228 := @Cash.Proof.both ℝ _ qq2536 qq2387 qq3169 qq2832 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3226 qq3227 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3229 := @Cash.Proof.cLeaf ℝ qq11 qq396 (⟨17857, 0, 398041599999999⟩) (⟨0, 17857, 398041599999999⟩) rfl
                                                                                have qq3230 := @Cash.Proof.cLeaf ℝ qq11 qq418 (⟨17857, 0, 3980415⟩) (⟨0, 17857, 3980415⟩) rfl
                                                                                have qq3231 := @Cash.Proof.aLeaf ℝ qq11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨177959, 0, 124387⟩)
                                                                                  (⟨0, 53571, 124387⟩) (⟨1, 0, 0⟩) rfl
                                                                                have qq3232 := @Cash.Proof.both ℝ _ qq424 (Cash.Proof.leaf ⟨177959, 0, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq3031 (Cash.Proof.leaf ⟨0, 53571, 124387⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq3230 qq3231 qq1351
                                                                                have qq3233 := Cash.Proof.both _ _ _ _ _ _ _ qq3229 qq3232 qq1351
                                                                                have qq3234 := Cash.Proof.both _ _ _ _ _ _ _ qq3233 qq3228 qq2258
                                                                                have qq3235 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq352 qq386) qq2767 qq2917 (Cash.Proof.node qq3171 qq3172) Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                                  (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq3223 qq3234 qq1351
                                                                                have qq3236 := @Cash.Proof.cLeaf ℝ qq11 qq1109 (⟨17857, 0, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) rfl
                                                                                have qq3237 := @Cash.Proof.cLeaf ℝ qq11 qq1252 (⟨17857, 0, 497551⟩) (⟨0, 17857, 497551⟩) rfl
                                                                                have qq3238 := @Cash.Proof.cLeaf ℝ qq11 qq1372 (⟨17857, 0, 9951039999⟩) (⟨0, 17857, 9951039999⟩) rfl
                                                                                have qq3239 := @Cash.Proof.cLeaf ℝ qq11 qq528 (⟨17857, 0, 9552998399999999⟩) (⟨0, 17857, 9552998399999999⟩) rfl
                                                                                have qq3240 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq3239 qq2199) qq3238 qq2266
                                                                                have qq3241 := Cash.Proof.both _ _ _ _ _ _ _ qq3237 qq3240 qq2199
                                                                                have qq3242 := @Cash.Proof.both ℝ _ qq2579 (Cash.Proof.node qq2654 qq2780) qq2812 (Cash.Proof.node qq3005 qq3180) Cash.Proof.z (Cash.Proof.leaf
                                                                                  ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩
                                                                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq3236 qq3241 qq2199
                                                                                have qq3243 := @Cash.Proof.cLeaf ℝ qq11 qq53 (⟨0, 17857, 777424999999⟩) (⟨17857, 0, 777424999999⟩) rfl
                                                                                have qq3244 := @Cash.Proof.cLeaf ℝ qq11 qq226 (⟨0, 124999, 310969999⟩) (⟨124999, 0, 310969999⟩) rfl
                                                                                have qq3245 := @Cash.Proof.both ℝ _ qq349 qq2787 qq2874 qq3191 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3243 qq3244 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3246 := @Cash.Proof.cLeaf ℝ qq11 qq1215 (⟨0, 17857, 1554849999999⟩) (⟨17857, 0, 1554849999999⟩) rfl
                                                                                have qq3247 := @Cash.Proof.cLeaf ℝ qq11 qq361 (⟨0, 17857, 99510399999999⟩) (⟨17857, 0, 99510399999999⟩) rfl
                                                                                have qq3248 := @Cash.Proof.both ℝ _ qq2617 qq370 qq2898 qq2902 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3246 qq3247 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3249 := @Cash.Proof.cLeaf ℝ qq11 qq798 (⟨0, 17857, 1243879999⟩) (⟨17857, 0, 1243879999⟩) rfl
                                                                                have qq3250 := @Cash.Proof.both ℝ _ qq2789 qq2461 qq2906 qq2913 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3248 qq3249 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3251 := @Cash.Proof.cLeaf ℝ qq11 qq415 (⟨0, 17857, 1990207⟩) (⟨17857, 0, 1990207⟩) rfl
                                                                                have qq3252 := @Cash.Proof.both ℝ _ qq2791 qq425 qq2915 qq2934 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3250 qq3251 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3253 := @Cash.Proof.both ℝ _ qq2793 qq2794 (Cash.Proof.node qq2874 qq3191)
                                                                                  (Cash.Proof.node qq2915 qq2934) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3245 qq3252 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3254 := @Cash.Proof.cLeaf ℝ qq11 qq1000 (⟨0, 17857, 796083199999999⟩) (⟨17857, 0, 796083199999999⟩) rfl
                                                                                have qq3255 := @Cash.Proof.cLeaf ℝ qq11 qq170 (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                                                                have qq3256 := Cash.Proof.both _ _ _ _ _ _ _ qq3254 qq3255 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3257 := @Cash.Proof.cLeaf ℝ qq11 qq1369 (⟨0, 17857, 4975519999⟩) (⟨17857, 0, 4975519999⟩) rfl
                                                                                have qq3258 := @Cash.Proof.cLeaf ℝ qq11 qq438 (⟨0, 17857, 38211993599999999⟩) (⟨17857, 0, 38211993599999999⟩) rfl
                                                                                have qq3259 := @Cash.Proof.both ℝ _ qq2707 qq2332 qq2843 qq2853 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3257 qq3258 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3260 := @Cash.Proof.both ℝ _ qq2747 qq2796 (Cash.Proof.node qq2819 qq1697) qq2854 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3256 qq3259
                                                                                  (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3261 := Cash.Proof.both _ _ _ _ _ _ _ qq3260 qq3253 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3262 := @Cash.Proof.cLeaf ℝ qq11 qq1284 (⟨0, 17857, 3184332799999999⟩) (⟨17857, 0, 3184332799999999⟩) rfl
                                                                                have qq3263 := @Cash.Proof.cLeaf ℝ qq11 qq56 (⟨0, 53571, 1554849999999⟩) (⟨53571, 0, 1554849999999⟩) rfl
                                                                                have qq3264 := @Cash.Proof.cLeaf ℝ qq11 qq1002 (⟨17857, 0, 796083199999999⟩) (⟨0, 17857, 796083199999999⟩) rfl
                                                                                have qq3265 := Cash.Proof.both _ _ _ _ _ _ _ qq3263 qq3264 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3266 := @Cash.Proof.both ℝ _ qq2648 qq2803 qq3020 qq3211 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3262 qq3265 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3267 := @Cash.Proof.cLeaf ℝ qq11 qq860 (⟨0, 17857, 3109699999999⟩) (⟨17857, 0, 3109699999999⟩) rfl
                                                                                have qq3268 := @Cash.Proof.cLeaf ℝ qq11 qq784 (⟨0, 17857, 19435624⟩) (⟨17857, 0, 19435624⟩) rfl
                                                                                have qq3269 := @Cash.Proof.both ℝ _ qq2563 qq2494 qq3100 qq3105 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3267 qq3268 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3270 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq2648 qq2803) (Cash.Proof.node qq2563 qq2494)
                                                                                  (Cash.Proof.node qq3020 qq3211) qq3106 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq3266 qq3269 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3271 := Cash.Proof.both _ _ _ _ _ _ _ qq3261 qq3270 (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)
                                                                                have qq3272 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq3235 qq3242 qq27) qq3271 (@Cash.Proof.azr ℝ _ _)
                                                                                have qq3275 := fun (qq1 : ¬2 * qq6 + 4 * qq8 * qq9 ≤ qq10 * qq10) => have qq514 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq513
                                                                                  (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq521 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq11 (⟨1, 0, 1⟩) rfl)
                                                                                  (Cash.Proof.mulL _ _ _ _ _ _ qq519 qq515 qq520) (Cash.L.packD _ _ qq514) :); have qq522 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl)
                                                                                  (Cash.Proof.mulL _ _ _ _ _ _ qq474 qq466 qq475) qq521 :); have qq539 := (fun (qq462 : Cash.L.D (Cash.Proof.node qq463 qq464) 6) =>
                                                                                  have qq468 := (@Cash.L.posScaleD ℝ _ (Cash.Proof.node qq463 qq464) qq437 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) 6 (@Cash.Proof.hpos ℝ qq11
                                                                                  (⟨2, 0, 0⟩) rfl) qq467 qq462 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq441 qq524 qq527 qq531 _ 5 _ 7 qq468 (Cash.L.packD _ _
                                                                                  (Cash.Proof.hsq _ _ qq470)) qq522 qq537 (@Eq.refl Bool true) :) :); have qq540 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq467
                                                                                  (Cash.L.refute _ _ qq539) :); have qq1654 := (fun (qq1642 : Cash.L.D qq536 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq441 qq524 qq527 qq531 _ _ _ 6
                                                                                  (@Cash.L.posScaleD ℝ _ _ qq437 _ 7 (@Cash.Proof.hpos ℝ qq11 (⟨2, 0, 0⟩) rfl) qq467 (@Cash.L.topD ℝ _ _)) (Cash.L.refute _ _ qq1652) qq522
                                                                                  (@Cash.L.negD ℝ _ qq536 _ 5 qq534 qq1642) rfl :); have qq1655 := (Cash.L.negD _ _ _ qq534 (Cash.L.refute _ _ qq1654) :);
                                                                                  have qq1656 := (@Cash.L.unpackD ℝ qq11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq528) qq530) Cash.Proof.Kind.gt qq1655 :);
                                                                                  have qq1660 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq1641 (Cash.Proof.hmul _ _ _ _ _ qq1656 qq590 qq1659) (@Cash.Proof.both ℝ _ qq1639 _ _ _ _ _ _
                                                                                  (@Cash.Proof.aj ℝ _ qq1639 _) (@Cash.Proof.left0 ℝ _ qq1636 qq1637 _ _ _ (@Cash.Proof.aj ℝ _ qq1636 _) (@Cash.Proof.aj ℝ _ _ qq1637))
                                                                                  (@Cash.Proof.aj ℝ _ _ _)) :); have qq1675 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1617 qq1660 qq1674 :);
                                                                                  have qq1881 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1675 qq1844 qq1880 :);
                                                                                  have qq2244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1881 qq2188 qq2243 :); have qq2305 := (fun (qq542 : Cash.L.D qq545 1) =>
                                                                                  have qq589 := (@Cash.L.unpackD ℝ qq11 qq545 Cash.Proof.Kind.gt qq542 :); have qq599 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt qq545
                                                                                  (Cash.Proof.leaf ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                                                  ⟨17857, 0, 25474662399751223⟩ Cash.Proof.eps) qq594) qq596) qq589 qq590 qq598 :);
                                                                                  have qq612 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq605 qq599 qq611 :); have qq625 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                                                  (Cash.Proof.heqMul _ _ _ qq407 qq624) qq612 (Cash.Proof.right0 _ _ _ _ _ qq620 qq621) :);
                                                                                  have qq781 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq625 qq766 (Cash.Proof.both _ _ _ _ _ _ _ qq777 qq779 qq780) :);
                                                                                  have qq821 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq781 qq808 qq820 :);
                                                                                  have qq855 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq588 qq821 qq854 :);
                                                                                  have qq1504 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq855 qq1443 qq1503 :);
                                                                                  have qq2303 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1504 qq2244 qq2302 :);
                                                                                  have qq2304 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq32 qq2303 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq34 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2304 :) :); have qq2324 := (fun (qq428 : Cash.L.D qq440 6) =>
                                                                                  Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _
                                                                                  (@Cash.Proof.ajs ℝ qq11 qq436 qq432) qq441 qq442 qq443 qq2315 qq2317 qq2319 qq2321 qq461 _ _ _ _ _ _ qq540 qq2322 qq541
                                                                                  (Cash.L.refute _ _ qq2305) qq428 qq2313 (@Eq.refl Bool true) :); have qq2325 := (@Cash.L.unpackD ℝ qq11 qq440 Cash.Proof.Kind.gt
                                                                                  (Cash.L.refute _ _ qq2324) :); have qq2334 := (Cash.Proof.hmul _ _ _ _ _ qq2325 qq2326 (Cash.Proof.mulL _ _ _ _ _ _ qq2330 qq2327 qq2333) :);
                                                                                  have qq2335 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq427 qq2334 (@Cash.Proof.both ℝ _ qq424 qq425 _ qq2332 _ _ _
                                                                                  (@Cash.Proof.right0 ℝ _ _ qq2331 qq424 _ _ (@Cash.Proof.ajs ℝ _ qq424 _) (@Cash.Proof.aj ℝ _ _ qq2331)) (@Cash.Proof.ajs ℝ _ qq425 qq2332)
                                                                                  (@Cash.Proof.aj ℝ _ _ _)) :); have qq2343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq407 qq412) qq2335
                                                                                  (Cash.Proof.right0 _ _ _ _ _ qq2341 qq2342) :); have qq2420 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq2343 qq2404 qq2419 :);
                                                                                  have qq2525 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq2420 qq2501 qq2524 :);
                                                                                  have qq2559 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq389 qq2525 qq2558 :);
                                                                                  have qq2809 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2559 qq2757 qq2808 :);
                                                                                  have qq2858 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq2848 (Cash.Proof.hmul _ _ _ _ _ qq1656 qq2326 qq2851) qq2857 :);
                                                                                  have qq2871 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq2839 qq2858 qq2870 :);
                                                                                  have qq3002 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq2871 qq2969 qq3001 :);
                                                                                  have qq3220 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq3002 qq3165 qq3219 :);
                                                                                  have qq3273 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq2809 qq3220 qq3272 :);
                                                                                  have qq3274 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq32 qq3273 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq34 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq11 Cash.Proof.z)) :); (Cash.Proof.hfalse qq3274 :)
                                                                                exact Classical.byContradiction qq3275)
  linear_combination b + 2*m + cost + t.I.L*rate + t.I.dust^8*(drop + 2*x.stretch_ramp) + 4*t.I.L*toll
