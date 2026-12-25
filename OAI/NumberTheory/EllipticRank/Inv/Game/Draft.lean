-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Sep
public import OAI.NumberTheory.EllipticRank.Inv.Game.Excess
public import OAI.NumberTheory.EllipticRank.Inv.Game.Basket

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book

def excess (B : P.Book) (p : P.Table) (h : P.Heights) (t : B.Tx) :=
  t.val.excess p h

variable {E : P.Extra} {B : P.Book}

/-- Apply separation to excess vectors attainable by quotes and capped heights. -/
theorem dual (bad : ¬B.Solved E) :
    ∃ w : B.Tx → ℝ, (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
      ∀ p h, B.Quoted E p → P.Cap h → 0 ≤ ∑ t, w t * B.excess p h t := by
  let s : Set (B.Tx → ℝ) :=
    {x | ∃ p h, B.Quoted E p ∧ P.Cap h ∧ x = B.excess p h}
  have cs : Convex ℝ s := by
    apply Blend.convex
    rintro m _ _ ⟨p,h,u,v,rfl⟩ ⟨q,k,u',v',rfl⟩
    exact ⟨_,_,u.blend m u',v.blend m v',
      funext fun t => Eq.symm (t.val.excess_blend m)⟩
  have no : ∀ x ∈ s, ¬∀ i, x i < 0 := by
    rintro _ ⟨p,h,u,v,rfl⟩ g
    exact bad ⟨p,h,u,v,fun t ht => Trade.honest.mpr (g ⟨t,ht⟩).le⟩
  have : Nonempty B.Tx := B.ne.coe_sort
  obtain ⟨w,u,v,g⟩ := frequencies s cs no
  exact ⟨w,u,v,fun p h a b => g _ ⟨p,h,a,b,rfl⟩⟩

/-- Scale frequencies by T and ceil each multiplicity; bound aggregate loss. -/
theorem round_dual (bad : ¬B.Solved E) :
    ∃ b : Multiset B.Tx, P.s.T ≤ b.card ∧ b.card ≤ 2 * P.s.T ∧
      ∀ p h, B.Quoted E p → P.Cap h → -((P.s.M : ℝ)^32) ≤ dot (B.excess p h) b := by
  obtain ⟨w,u,v,g⟩ := dual bad
  let m t := ⌈(P.s.T : ℝ) * w t⌉₊
  have lo t : (P.s.T : ℝ) * w t ≤ m t := Nat.le_ceil _
  have up t : (m t : ℝ) ≤ (P.s.T : ℝ) * w t + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (u t))).le
  let b : Multiset B.Tx := ∑ t, m t • ({t} : Multiset B.Tx)
  have card : (b.card : ℝ) = ∑ t, (m t : ℝ) := by simp [b]
  have ct : Fintype.card B.Tx ≤ _ := (Fintype.card_coe _).trans_le B.nt
  refine ⟨b,?_,?_,?_⟩
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun t _ => lo t)
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    exact Nat.cast_le.mp a
  · have a := sum_add_err up
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.T P.s
     let q3 := 2 * q2
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Multiset.card b))
     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
     let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q7) rfl
     have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q6 q8
     have q10 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 q2) q9
     have q11 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q10 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q14 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q15 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q13 q14
     have q16 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q11 q15
     have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q16 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Fintype.card (Tx B)))
     have q20 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps)
     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q4) q21
     have q23 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps))
     have q24 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q6 q22 q23
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) 1 RankCircuits.Cash.Proof.eps))
     have q27 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q7)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps))
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q25) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q26 q27)
     have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 a
     have q30 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q30 (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have q32 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q33 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps))
     have q34 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q32) q33
     have q36 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q37 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.M) _ _ _ 1 1 q36
     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q38
     have q40 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.M 2) q39
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q42 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 2 RankCircuits.Cash.Proof.eps
     have q43 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps))
     have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q41) q43
     have q45 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card (Tx B)) (P.s.M ^ 2 :) ct
     have q47 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q47
     have q49 := Grains.Proof.lower _ _ _ q48 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q50 := Grains.Proof.lower _ _ _ q49 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q51 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q52 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q53 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q50 q51) (Grains.Proof.head _ _ _ _ q52)
     have q54 := Grains.Proof.step _ _ _ q53 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q52)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast q2)) rfl
     have q55 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q50 q51) (Grains.Proof.head _ _ _ _ q52) 2 0 _ 999998 RankCircuits.Cash.Proof.eps q7 q54 rfl
     have q56 := Grains.Proof.step _ _ _ q50 q51 0 0 _ 63999872 q42 q7 q55 rfl
     have q57 := Grains.Proof.step _ _ _ q49 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047995904 q42 q7 q56 rfl
     have q58 := Grains.Proof.step _ _ _ q48 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q42 q7 q57 rfl
     have q59 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535868928 q42 q7 q58 rfl
     have q60 := Grains.Proof.repay 1000000 65535868928 13 q42 q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q42)) (Grains.Proof.b_one 1000000 rfl) q59 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q61 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q42) rfl
     have q64 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q64
     have q66 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 q61 q65
     have q67 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q68 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q66 q67 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q69 := Grains.Proof.lower _ _ _ q53 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q52))
     have q70 := Grains.Proof.pre_pos _ 1 _ q69 Grains.Proof.eps_pos
     have q71 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q70 rfl
     have q72 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q7 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
     have q74 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42))
     have q75 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q72 q73) q74
     have q76 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q68 q71 q75
     have q78 := fun (q1 : ¬Multiset.card b ≤ q3) => have q18 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (Multiset.card b) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) q29 q34 :); have q46 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q35
       (RankCircuits.Cash.Proof.certify _ _ _ _ q44 q45) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q41
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q76 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ rfl) q14) q14) :);
       (RankCircuits.Cash.Proof.hfalse q77 :)
     exact Classical.byContradiction q78)
  · intro p h q cap
    have a := sum_add_err
      (f := fun t => P.s.T * (w t * B.excess p h t))
      (g := fun t => m t * B.excess p h t)
      (r := (P.s.M : ℝ)^30)

      (fun t => by
        have nn : -((P.s.M : ℝ)^30) ≤ B.excess p h t := t.val.excess_low q.blanket cap
        (set_option backward.isDefEq.respectTransparency false in
         let qq2 : ℝ := Nat.cast (Scale.T P.s)
         let qq3 := excess B p h t
         let qq4 : ℝ := Nat.cast P.s.M
         let qq5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq6 := RankCircuits.Cash.Proof.pre (w t) 1 RankCircuits.Cash.Proof.eps
         have qq7 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq6)
         have qq8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq7 rfl
         have qq9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 (w t)) qq8
         have qq10 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq9 (@RankCircuits.Cash.Proof.normOne ℝ qq5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         let qq11 : ℝ := Nat.cast ⌈qq2 * w t⌉₊
         let qq12 := RankCircuits.Cash.Proof.pre qq11 1 RankCircuits.Cash.Proof.eps
         have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq11) qq13
         let qq15 := RankCircuits.Cash.Proof.pre qq2 1 qq6
         have qq16 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15)) (RankCircuits.Cash.Proof.leaf
           ⟨0, 1, 0⟩ qq12)
         have qq17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq10 qq14 qq16
         have qq18 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq17 (up t)
         have qq19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have qq20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq19
         have qq21 := Grains.Proof.lower _ _ _ qq20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have qq22 := Grains.Proof.lower _ _ _ qq21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have qq25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq22 qq23) (Grains.Proof.head _ _ _ _ qq24)
         have qq26 := Grains.Proof.pre_pos _ 30 _ qq25 Grains.Proof.eps_pos
         have qq27 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq6)
         have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 rfl
         have qq29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 (w t)) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq3) qq28
         let qq30 := RankCircuits.Cash.Proof.pre qq3 1 qq6
         have qq31 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq30)
         have qq32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq31 (@Eq.refl Bool true)
         have qq33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq2) qq29 qq32
         let qq34 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
         have qq35 := RankCircuits.Cash.Proof.preL qq11 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq34)
         have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 (@Eq.refl Bool true)
         have qq37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq11) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq3) qq36
         have qq38 := @RankCircuits.Cash.Proof.epsL ℝ qq5 RankCircuits.Cash.Proof.eps
         have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 qq38) rfl
         have qq40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq4)) qq39
         have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 2 1 qq38) rfl
         have qq42 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq40 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq4) qq41
         have qq43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 3 3 qq38) rfl
         have qq44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq42 qq43
         have qq45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 6 1 qq38) rfl
         have qq46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq44 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq4) qq45
         have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 7 7 qq38) rfl
         have qq48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq46 qq47
         have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 14 1 qq38) rfl
         have qq50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq48 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq4) qq49
         have qq51 := RankCircuits.Cash.Proof.preB qq4 _ _ _ 15 15 qq38
         have qq52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
         have qq53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq50 qq52
         have qq54 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq37 qq53 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         let qq55 := RankCircuits.Cash.Proof.pre qq4 30 RankCircuits.Cash.Proof.eps
         have qq56 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq57 := @RankCircuits.Cash.Proof.azl ℝ qq5 RankCircuits.Cash.Proof.z
         let qq58 := RankCircuits.Cash.Proof.pre qq11 1 qq34
         have qq59 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq56 qq59 qq57
         have qq61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq33 (RankCircuits.Cash.Proof.normNeg _ _ _ qq54 qq60) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
           (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
         have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq64 := @RankCircuits.Cash.Proof.normNeg ℝ _ (qq2 * w t) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) qq9 qq63
         have qq65 := @RankCircuits.Cash.Proof.ajs ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15)
         have qq66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq11) qq64 qq65
         have qq67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq66 (lo t)
         have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq69 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ qq53 qq56) qq68
         have qq70 := @RankCircuits.Cash.Proof.ajs ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq34) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq55)
         have qq71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq3) qq69 qq70
         have qq72 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 nn
         have qq73 := @RankCircuits.Cash.Proof.preR ℝ _ qq4 qq15 RankCircuits.Cash.Proof.eps qq15 30 (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq15)
         have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq73 (@Eq.refl Bool true)
         have qq75 := @RankCircuits.Cash.Proof.preR ℝ _ qq4 qq12 RankCircuits.Cash.Proof.eps qq12 30 (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq12)
         have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 (@Eq.refl Bool true)
         let qq77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq4 30 qq15)
         let qq78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq4 30 qq12)
         have qq79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq74 qq76 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq77 qq78)
         have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 qq27) (@Eq.refl Bool true)
         let qq81 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq2 1 qq30)
         let qq82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq58
         have qq83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq80 qq36 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq81 qq82)
         have qq84 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.node qq78 qq77) (RankCircuits.Cash.Proof.node qq81 qq82)
         have qq85 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq79 qq83 qq84
         have qq86 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq67 qq72 qq85
         have qq88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq55) rfl
         have qq89 := @RankCircuits.Cash.Proof.preL ℝ _ qq4 RankCircuits.Cash.Proof.eps qq15 qq15 30 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq15)
         have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq89 (@Eq.refl Bool true)
         let qq91 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq55
         have qq92 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq88 qq90 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq91 qq77)
         have qq93 := @RankCircuits.Cash.Proof.preL ℝ _ qq4 RankCircuits.Cash.Proof.eps qq12 qq12 30 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq12)
         have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 (@Eq.refl Bool true)
         have qq95 := @RankCircuits.Cash.Proof.ajs ℝ qq5 (RankCircuits.Cash.Proof.node qq77 qq91) qq78
         have qq96 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq92 qq94 qq95
         have qq99 := fun (qq1 : (¬qq2 * (w t * qq3) ≤ Nat.cast (m t) * qq3 + qq4 ^ 30 :)) => have qq62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq61 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
           have qq87 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq62 qq86 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq78 qq77 _ _ _
           (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq77) (@RankCircuits.Cash.Proof.aj ℝ _ qq78 _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq81 qq82 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq58 _ _ (@Eq.refl Bool true)) qq57) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have qq97 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
           (⟨1, 0, 0⟩) _ qq26 rfl) qq87 qq96 :); have qq98 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq18 qq97 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
           (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq63 qq57) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq12 _ _ (@Eq.refl Bool true)) qq57) :); (RankCircuits.Cash.Proof.hfalse qq98 :)
         exact Classical.byContradiction qq99))
    rw [← Finset.mul_sum] at a
    simp only [b,map_sum,map_nsmul,dot_singleton,nsmul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast P.s.M
     let qq3 := ∑ x, Nat.cast (m x) * excess B p h x
     have qq4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have qq5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq4
     have qq6 := Grains.Proof.lower _ _ _ qq5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have qq7 := Grains.Proof.lower _ _ _ qq6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have qq8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have qq9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have qq10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq7 qq8) (Grains.Proof.head _ _ _ _ qq9)
     have qq11 := Grains.Proof.pre_pos _ 30 _ qq10 Grains.Proof.eps_pos
     let qq12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq13 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (g _ _ q cap)
     have qq14 := Grains.Proof.lower _ _ _ qq10 (@Grains.Proof.head qq2 _ 1000000 _ (@Grains.Proof.tail _ qq2 64 _ qq9))
     have qq15 := Grains.Proof.pre_pos _ 1 _ qq14 Grains.Proof.eps_pos
     let qq16 := ∑ i, w i * excess B p h i
     let qq17 := RankCircuits.Cash.Proof.pre qq16 1 RankCircuits.Cash.Proof.eps
     let qq18 : ℝ := Nat.cast (Scale.T P.s)
     have qq19 := RankCircuits.Cash.Proof.preR qq18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq17)
     have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq19 (@Eq.refl Bool true)
     have qq21 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq15 rfl) qq20
     have qq22 := @RankCircuits.Cash.Proof.normAtom ℝ qq12 (Nat.cast (Fintype.card (Tx B)))
     have qq23 := @RankCircuits.Cash.Proof.epsL ℝ qq12 RankCircuits.Cash.Proof.eps
     have qq24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 1 1 qq23) rfl
     have qq25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq2)) qq24
     have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 2 1 qq23) rfl
     have qq27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq25 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq2) qq26
     have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 3 3 qq23) rfl
     have qq29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq27 qq28
     have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 6 1 qq23) rfl
     have qq31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq29 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq2) qq30
     have qq32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 7 7 qq23) rfl
     have qq33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq31 qq32
     have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 14 1 qq23) rfl
     have qq35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq33 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq2) qq34
     have qq36 := RankCircuits.Cash.Proof.preB qq2 _ _ _ 15 15 qq23
     have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
     have qq38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq35 qq37
     let qq39 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card (Tx B))) 1 RankCircuits.Cash.Proof.eps
     have qq40 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 30 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq39)
     have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
     have qq42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq22 qq38 qq41
     let qq43 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
     let qq44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq2 30 qq39)
     have qq45 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) qq44
     have qq46 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq3) qq42 qq45
     have qq47 := @RankCircuits.Cash.Proof.preL ℝ _ qq18 RankCircuits.Cash.Proof.eps qq17 qq17 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq17)
     have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 (@Eq.refl Bool true)
     have qq49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq18) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq16) qq48
     have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 (RankCircuits.Cash.Proof.pre qq18 1 qq17) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq46 (RankCircuits.Cash.Proof.normNeg _ _ _ qq49 qq50) (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq44 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ qq44))
     have qq52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq51 a
     have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 4 4 qq23) rfl
     have qq54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 2 2 qq23) rfl
     have qq55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq25 qq54
     have qq56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq55 qq53
     have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 8 8 qq23) rfl
     have qq58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq56 qq57
     have qq59 := RankCircuits.Cash.Proof.preB qq2 _ _ _ 16 16 qq23
     have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
     have qq61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq58 qq60
     have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 (RankCircuits.Cash.Proof.pre qq2 32 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq64 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq43) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq3) qq63
     let qq65 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq2 32 RankCircuits.Cash.Proof.eps)
     have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq65 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq43)
     have qq67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ qq61 qq62) qq64 qq66
     have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq2 _ _ _ 30 2 qq23) rfl
     have qq72 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 30 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq39)
     have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq72 rfl
     have qq74 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq71 qq73 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq65 qq44)
     have qq76 := @RankCircuits.Cash.Proof.sendCmp ℝ qq12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card (Tx B)) (P.s.M ^ 2 :) ct
     have qq77 := @RankCircuits.Cash.Rules.castNatPow ℝ qq12 P.s.M 2
     have qq78 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq2 2 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq39)
     have qq80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq77 qq25) (RankCircuits.Cash.Proof.normNeg _ _ _ qq22 qq78) qq79
     have qq81 := RankCircuits.Cash.Proof.certify _ _ _ _ qq80 qq76
     have qq83 := fun (qq1 : (¬-qq2 ^ 32 ≤ qq3 :)) => have qq68 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq67 (@RankCircuits.Cash.Proof.negLE ℝ _ _ qq3 qq1) :);
       have qq69 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq52 qq68 (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq44 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq65 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq65) qq63
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq44)) :); have qq70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq21 qq69
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ qq44 _ qq65 _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq65 _ _ _ qq65 qq50 (@RankCircuits.Cash.Proof.azr ℝ _ qq65)) (@RankCircuits.Cash.Proof.aj ℝ _ qq65 qq44)) :);
       have qq75 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq11 rfl) qq70 qq74 :); have qq82 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq75 qq81
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq78 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse qq82 :)
     exact Classical.byContradiction qq83)

theorem excess_eq (r : B.Play) (p : P.Table) (h : P.Heights) :
    dot (B.excess p h) r.pools =
    r.earnings p - r.debts h -
      ((r.count : ℝ) * (P.s.M : ℝ)⁻¹ + r.total Trade.vol / P.s.G) := by
  unfold excess Trade.excess Scale.slack
  rw [dot_sub,dot_sub,dot_add,dot_const,nsmul_eq_mul,dot_div]
  rfl

/-- If book unsolved, get a single threatening play against all quotes and capped heights.
On rounded play the slack allowed in honesty now pays for rounding and a margin. -/
theorem threat (bad : ¬B.Solved E) : ∃ r : B.Play, r.Threat E := by
  obtain ⟨b,n,c,g⟩ := round_dual bad
  obtain ⟨r,rfl⟩ := Basket.partition b
  let p : B.Play := ⟨r,n,c⟩
  refine ⟨p,fun q h u v => ?_⟩
  have i := g q h u v
  change _ ≤ dot _ p.pools at i
  rw [excess_eq] at i
  unfold Basket.bulk
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Basket.total p.toBasket Trade.vol
   let qq3 : ℝ := Nat.cast (Basket.count p.toBasket)
   let qq4 : ℝ := Nat.cast P.s.M
   let qq5 : ℝ := Nat.cast P.s.G
   let qq6 := qq5 ^ 2
   let qq7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq8 := @RankCircuits.Cash.Proof.sendCmp ℝ qq7 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s) (Basket.count p.toBasket) (@Play.many P B p)
   have qq9 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Nat.cast (Scale.T P.s))
   let qq10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Scale.T P.s)) 1 RankCircuits.Cash.Proof.eps
   have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq12 := RankCircuits.Cash.Proof.pre qq3 1 RankCircuits.Cash.Proof.eps
   let qq13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
   let qq14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
   have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3) (RankCircuits.Cash.Proof.normNeg _ _ _ qq9 qq11) (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq13 qq14)
   have qq16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have qq17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16
   have qq18 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have qq19 := Grains.Proof.lower _ _ _ qq18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq21 := Grains.Proof.step _ _ _ qq19 qq20 0 2 _ 2 _ _ (Grains.Proof.nil qq5) rfl
   let qq22 := RankCircuits.Cash.Proof.pre qq5 2 RankCircuits.Cash.Proof.eps
   have qq23 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 RankCircuits.Cash.Proof.eps qq22 qq21 rfl
   have qq24 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps qq22 qq23 rfl
   have qq25 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps qq22 qq24 rfl
   let qq26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
   have qq27 := Grains.Proof.repay 1000000 2048 13 RankCircuits.Cash.Proof.eps qq22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) qq26) (Grains.Proof.b_one 1000000 rfl) qq25 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq28 := @RankCircuits.Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have qq29 := @RankCircuits.Cash.Proof.epsL ℝ qq7 RankCircuits.Cash.Proof.eps
   have qq30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) qq29 rfl
   have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq22) rfl
   have qq32 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq22)
   have qq33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq30 qq31 qq32
   have qq34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq27 qq28 qq33
   have qq35 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ qq19 qq20) Grains.Proof.eps_pos
   have qq36 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq35 rfl
   have qq37 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq26
   have qq38 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have qq39 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq38 qq37
   have qq40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq34 qq36 qq39
   have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq10) rfl
   have qq42 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq10)
   have qq43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq42 rfl
   let qq44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
   let qq45 := RankCircuits.Cash.Proof.pre qq5 2 qq10
   let qq46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq45
   have qq47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq41 qq43 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq44 qq46)
   have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq12) (@Eq.refl Bool true)
   have qq49 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq12)
   have qq50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 rfl
   let qq51 := RankCircuits.Cash.Proof.pre qq5 2 qq12
   have qq52 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq51)
   have qq53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq48 qq50 qq52
   have qq54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq47 qq53 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq55 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ qq15 qq8) qq40 qq54
   have qq56 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Play.vol_nn P B p)
   have qq57 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq58 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq57) 1 1 _ 0 _ _ (Grains.Proof.nil qq4) rfl
   let qq59 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
   have qq60 := Grains.Proof.step _ _ _ qq19 qq20 0 1 _ 1 qq59 qq59 qq58 rfl
   let qq61 := RankCircuits.Cash.Proof.pre qq5 1 qq59
   have qq62 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 qq59 qq61 qq60 rfl
   have qq63 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 qq59 qq61 qq62 rfl
   have qq64 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16 0 0 _ 1024 qq59 qq61 qq63 rfl
   let qq65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq61
   have qq66 := Grains.Proof.repay 1000000 1024 13 qq59 qq61 (RankCircuits.Cash.Proof.node qq65 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq59))
     (Grains.Proof.b_one 1000000 rfl) qq64 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq61) rfl
   have qq68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq59) rfl
   let qq69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq59
   have qq70 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq61) qq69
   have qq71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq67 qq68 qq70
   have qq72 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq66 qq28 qq71
   have qq73 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq57)
   have qq74 := Grains.Proof.pre_pos _ 1 _ qq73 Grains.Proof.eps_pos
   have qq75 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ qq19 qq20) qq74
   have qq76 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq75 rfl
   have qq77 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq61 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have qq78 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq77 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq65 qq69)
   have qq79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq72 qq76 qq78
   let qq80 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
   have qq81 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq80)
   have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 qq81) (@Eq.refl Bool true)
   have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq81 rfl
   let qq84 := RankCircuits.Cash.Proof.pre qq4 1 qq80
   let qq85 := RankCircuits.Cash.Proof.pre qq5 1 qq84
   let qq86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq84
   have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq85) qq86
   have qq88 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq82 qq83 qq87
   have qq89 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq56 qq79 qq88
   let qq90 := qq4⁻¹
   have qq91 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq90)
   let qq92 := RankCircuits.Cash.Proof.pre qq90 1 RankCircuits.Cash.Proof.eps
   have qq93 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq92)
   have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq93 rfl
   have qq95 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3) qq91 qq94
   let qq96 := RankCircuits.Cash.Proof.pre qq5⁻¹ 1 RankCircuits.Cash.Proof.eps
   have qq97 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq96)
   have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq97 rfl
   have qq99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (qq5⁻¹)) qq98
   have qq100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq7 qq2 qq5) qq99
   have qq101 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq95 qq100 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq102 := @RankCircuits.Cash.Proof.azl ℝ qq7 RankCircuits.Cash.Proof.z
   let qq103 := RankCircuits.Cash.Proof.pre qq2 1 qq96
   have qq104 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq105 := RankCircuits.Cash.Proof.pre qq3 1 qq92
   have qq106 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq104 qq106 qq102
   have qq108 := RankCircuits.Cash.Proof.normNeg _ _ _ qq101 qq107
   have qq109 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Play.earnings p q)
   have qq110 := @RankCircuits.Cash.Proof.normAtom ℝ qq7 (Play.debts p h)
   let qq111 := RankCircuits.Cash.Proof.pre (Play.debts p h) 1 RankCircuits.Cash.Proof.eps
   have qq112 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq113 := RankCircuits.Cash.Proof.normNeg _ _ _ qq110 qq112
   let qq114 := RankCircuits.Cash.Proof.pre (Play.earnings p q) 1 RankCircuits.Cash.Proof.eps
   let qq115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq114
   let qq116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq111
   have qq117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq109 qq113 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq115 qq116)
   let qq118 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq103
   let qq119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq105
   have qq120 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq118 qq115) (RankCircuits.Cash.Proof.node qq116 qq119)
   have qq121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq115 qq118) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq116 qq119) qq120
   have qq122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq117 qq108 qq121
   have qq123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 2 2 qq29) rfl
   have qq124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 qq29) rfl
   have qq125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq4 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4)) qq124
   have qq126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq125 qq123
   have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 4 4 qq29) rfl
   have qq128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq126 qq127
   have qq129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq4 _ _ _ 8 8 qq29) rfl
   have qq130 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq128 qq129
   have qq131 := RankCircuits.Cash.Proof.preB qq4 _ _ _ 16 16 qq29
   have qq132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 rfl
   have qq133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq130 qq132
   let qq134 := RankCircuits.Cash.Proof.pre qq4 32 RankCircuits.Cash.Proof.eps
   have qq135 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq136 := RankCircuits.Cash.Proof.normNeg _ _ _ qq133 qq135
   have qq137 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq138 := RankCircuits.Cash.Proof.normNeg _ _ _ qq136 qq137
   have qq139 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq122 qq138 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ qq118 qq115 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq118 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq115)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq140 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq139 i
   have qq141 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ qq19 qq20) Grains.Proof.eps_pos
   have qq142 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq134)
   have qq143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq142 rfl
   have qq144 := @RankCircuits.Cash.Proof.preR ℝ _ qq5 qq103 RankCircuits.Cash.Proof.eps qq103 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq103)
   have qq145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq144 (@Eq.refl Bool true)
   let qq146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq134)
   let qq147 := RankCircuits.Cash.Proof.pre qq5 1 qq103
   let qq148 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq147
   have qq149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq143 qq145 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq146 qq148)
   have qq150 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114)
   have qq151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq150 rfl
   let qq152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq114)
   have qq153 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.node qq148 qq146) qq152
   have qq154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq149 qq151 qq153
   have qq155 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111)
   have qq156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq155 rfl
   have qq157 := @RankCircuits.Cash.Proof.preR ℝ _ qq5 qq105 RankCircuits.Cash.Proof.eps qq105 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq105)
   have qq158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq157 (@Eq.refl Bool true)
   let qq159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq111)
   let qq160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq105)
   have qq161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq156 qq158 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq159 qq160)
   have qq162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq154 qq161 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq163 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq140 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq141 rfl) qq162
   have qq164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq80) (@Eq.refl Bool true)
   have qq165 := RankCircuits.Cash.Proof.preR qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq96)
   have qq166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 qq165) (@Eq.refl Bool true)
   let qq167 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq80
   have qq168 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq167 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq147)
   have qq169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq164 qq166 qq168
   have qq170 := RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq96)
   have qq171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq170 rfl
   have qq172 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq96)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq173 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq5) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (qq5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq141 rfl) qq171 qq172
   let qq174 := RankCircuits.Cash.Proof.node qq159 qq160
   have qq175 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq176 := @RankCircuits.Cash.Proof.left0 ℝ _ qq148 qq146 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq147) RankCircuits.Cash.Proof.z qq146 qq175 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq146)
   have qq177 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq176 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq152 qq146)
   have qq178 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq174 qq167) (RankCircuits.Cash.Proof.node qq152 qq146)
   have qq179 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq174 qq167) qq177 qq178
   have qq180 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq163 (RankCircuits.Cash.Proof.heqMul _ _ _ qq173 qq169) qq179
   have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq5 qq111 qq59 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq4 qq111 _ qq111 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111))) rfl
   have qq182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq5 qq105 qq59 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq4 qq105 _ qq105 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq105))) rfl
   let qq183 := RankCircuits.Cash.Proof.pre qq4 1 qq111
   let qq184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq183)
   let qq185 := RankCircuits.Cash.Proof.pre qq4 1 qq105
   let qq186 := RankCircuits.Cash.Proof.pre qq5 1 qq185
   let qq187 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq186
   have qq188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq181 qq182 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq184 qq187)
   have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq81 rfl
   have qq190 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.node qq187 qq184) qq86
   have qq191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq188 qq189 qq190
   have qq192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq5 qq114 qq59 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq4 qq114 _ qq114 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114))) rfl
   have qq193 := RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 (RankCircuits.Cash.Proof.preB qq4 _ _ _ 32 1 qq29)
   have qq194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq193 rfl
   let qq195 := RankCircuits.Cash.Proof.pre qq4 1 qq114
   let qq196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq195)
   let qq197 := RankCircuits.Cash.Proof.pre qq4 33 RankCircuits.Cash.Proof.eps
   let qq198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq197)
   have qq199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq192 qq194 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq196 qq198)
   have qq200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq191 qq199 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq201 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq180 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq74 rfl) qq200
   have qq202 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq92)
   have qq203 := @RankCircuits.Cash.Proof.preR ℝ _ qq5 (RankCircuits.Cash.Proof.pre qq4 1 qq92) qq12 qq185 1 (RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 qq202)
   have qq204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
   let qq205 := RankCircuits.Cash.Proof.pre qq5 1 qq12
   have qq206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq205) (@Eq.refl Bool true)
   let qq207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq205
   have qq208 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq207 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq186)
   have qq209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq206 qq204 qq208
   have qq210 := RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq92)
   have qq211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq210 rfl
   have qq212 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq4 1 qq92)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq213 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq90) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq74 rfl) qq211 qq212
   let qq214 := RankCircuits.Cash.Proof.node qq198 qq207
   have qq215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq7 qq198 qq207) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq196 qq214)
   have qq216 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq217 := @RankCircuits.Cash.Proof.left0 ℝ _ qq187 qq184 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq186) RankCircuits.Cash.Proof.z qq184 qq216 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq184)
   have qq218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq217 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq86 qq184)
   have qq219 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq196 qq214) (RankCircuits.Cash.Proof.node qq86 qq184)
   have qq220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq215 qq218 qq219
   have qq221 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq201 (RankCircuits.Cash.Proof.heqMul _ _ _ qq213 qq209) qq220
   have qq222 := RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 2 (RankCircuits.Cash.Proof.preB qq4 _ _ _ 33 1 qq29)
   have qq223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq222 rfl
   have qq224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq5 qq12 qq59 _ 1 2 (@RankCircuits.Cash.Proof.preR ℝ _ qq4 qq12 _ qq12 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq12))) rfl
   let qq225 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 3 (RankCircuits.Cash.Proof.pre qq4 34 RankCircuits.Cash.Proof.eps))
   let qq226 := RankCircuits.Cash.Proof.pre qq4 1 qq12
   let qq227 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 3 qq226)
   have qq228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq223 qq224 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq225 qq227)
   have qq229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq5 qq195 qq59 _ 1 2 (@RankCircuits.Cash.Proof.preB ℝ _ qq4 qq114 _ qq114 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114))) rfl
   let qq230 := RankCircuits.Cash.Proof.pre qq5 3 (RankCircuits.Cash.Proof.pre qq4 2 qq114)
   have qq231 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq230) (RankCircuits.Cash.Proof.node qq225 qq227)
   have qq232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq229 qq228 qq231
   have qq233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq5 qq84 qq59 _ 2 (@RankCircuits.Cash.Proof.preB ℝ _ qq4 qq80 _ qq80 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq80))) rfl
   have qq234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq5 qq183 qq59 _ 1 2 (@RankCircuits.Cash.Proof.preB ℝ _ qq4 qq111 _ qq111 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111))) rfl
   let qq235 := RankCircuits.Cash.Proof.pre qq4 2 qq80
   let qq236 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq235)
   let qq237 := RankCircuits.Cash.Proof.pre qq5 3 (RankCircuits.Cash.Proof.pre qq4 2 qq111)
   have qq238 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq236 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq237)
   have qq239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq233 qq234 qq238
   have qq240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq232 qq239 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq241 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ qq19 qq20) qq74
   have qq242 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq221 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq241 rfl) qq240
   let qq243 := RankCircuits.Cash.Proof.pre qq6⁻¹ 1 RankCircuits.Cash.Proof.eps
   have qq244 := RankCircuits.Cash.Proof.preL qq90 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq243)
   have qq245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq3 _ _ _ 1 qq244) (@Eq.refl Bool true)
   have qq246 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq243)
   have qq247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq246 rfl
   let qq248 := RankCircuits.Cash.Proof.pre qq2 1 qq243
   let qq249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq248
   let qq250 := RankCircuits.Cash.Proof.pre qq3 1 (RankCircuits.Cash.Proof.pre qq90 1 qq243)
   let qq251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq250
   have qq252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq247 qq245 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq249 qq251)
   have qq253 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ qq2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq2) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ qq3 qq4)
     (@RankCircuits.Cash.Proof.normMul ℝ _ qq3 qq90 qq13 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq90) qq94)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) qq252
   have qq254 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ qq6) qq253
   have qq255 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq110 qq254 (@RankCircuits.Cash.Proof.right1 ℝ _ qq249 qq251 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq251) (@RankCircuits.Cash.Proof.aj ℝ _ qq249 _))
   have qq256 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq257 := RankCircuits.Cash.Proof.normNeg _ _ _ qq109 qq256
   have qq258 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq249 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq114)
   have qq259 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq249 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq114)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq111) qq251)
   have qq260 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq258 qq259
   have qq261 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq255 qq257 qq260
   have qq263 := @RankCircuits.Cash.Proof.preR ℝ _ qq5 qq248 RankCircuits.Cash.Proof.eps qq248 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq248)
   have qq264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq263 (@Eq.refl Bool true)
   have qq265 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114)
   have qq266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq265 rfl
   let qq267 := RankCircuits.Cash.Proof.pre qq5 2 qq248
   let qq268 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq114)
   have qq269 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq267) qq268
   have qq270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq264 qq266 qq269
   have qq271 := RankCircuits.Cash.Proof.preR qq5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111)
   have qq272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq271 rfl
   have qq273 := @RankCircuits.Cash.Proof.preR ℝ _ qq5 qq250 RankCircuits.Cash.Proof.eps qq250 2 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq250)
   have qq274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq273 (@Eq.refl Bool true)
   let qq275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq111)
   let qq276 := RankCircuits.Cash.Proof.pre qq5 2 qq250
   have qq277 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq275 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq276)
   have qq278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq272 qq274 qq277
   have qq279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq270 qq278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 1 qq29) rfl
   have qq282 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq5 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq7 qq5)) qq281
   have qq283 := RankCircuits.Cash.Proof.preL qq5 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq243)
   have qq284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq283 rfl
   have qq285 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq243)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq286 := Grains.Proof.invert _ _ _ _ _ qq282 (@RankCircuits.Cash.Proof.normAtom ℝ qq7 (qq6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq35 rfl) qq284 qq285
   have qq287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq80) rfl
   have qq288 := @RankCircuits.Cash.Proof.preR ℝ _ qq2 qq243 RankCircuits.Cash.Proof.eps qq243 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq243)
   have qq289 := @RankCircuits.Cash.Proof.preL ℝ _ qq5 qq243 qq80 qq248 2 qq288
   have qq290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq289 (@Eq.refl Bool true)
   let qq291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq80
   have qq292 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq291 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq267)
   have qq293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq287 qq290 qq292
   have qq294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq105) (@Eq.refl Bool true)
   have qq295 := RankCircuits.Cash.Proof.preR qq90 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq243)
   have qq296 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq243 qq92 (RankCircuits.Cash.Proof.pre qq90 1 qq243) 1 qq295
   have qq297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 2 qq296) (@Eq.refl Bool true)
   let qq298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq105
   have qq299 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq298 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq276)
   have qq300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq294 qq297 qq299
   have qq301 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq293 qq300 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq302 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq267 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq303 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq267) qq268 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq267) RankCircuits.Cash.Proof.z qq268 qq302 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq268)
   have qq304 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq303 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq268 qq291)
   have qq305 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq306 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq276) qq275 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq276) RankCircuits.Cash.Proof.z qq275 qq305 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq275)
   have qq307 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq306 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq298 qq275)
   have qq308 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq268 qq291) (RankCircuits.Cash.Proof.node qq298 qq275)
   have qq309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq304 qq307 qq308
   have qq311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq81 rfl
   have qq312 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114)
   have qq313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 2 qq312) rfl
   have qq314 := @RankCircuits.Cash.Proof.ajs ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq195)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq84)
   have qq315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq313 qq311 qq314
   have qq316 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq105)
   have qq317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq316 rfl
   have qq318 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111)
   have qq319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 2 qq318) rfl
   have qq320 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq185) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 2 qq183))
   have qq321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq317 qq319 qq320
   have qq322 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq315 qq321 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq12) (@Eq.refl Bool true)
   have qq325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 qq202) rfl
   have qq326 := @RankCircuits.Cash.Proof.ajs ℝ qq7 qq13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq185)
   have qq327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq324 qq325 qq326
   have qq329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq5 qq195 qq59 _ 2 1 (@RankCircuits.Cash.Proof.preB ℝ _ qq4 qq114 _ qq114 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq114))) rfl
   have qq330 := RankCircuits.Cash.Proof.preR qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq12)
   have qq331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 qq330) rfl
   let qq332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq230
   let qq333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq226)
   have qq334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq329 qq331 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq332 qq333)
   have qq335 := RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq80)
   have qq336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR qq5 _ _ _ 1 qq335) rfl
   let qq337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq5 1 qq235)
   let qq338 := RankCircuits.Cash.Proof.node qq333 qq332
   have qq339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq336 qq334 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq337 qq338)
   have qq340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq5 qq183 qq59 _ 2 1 (@RankCircuits.Cash.Proof.preB ℝ _ qq4 qq111 _ qq111 1 1
     (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq111))) rfl
   have qq341 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq237) (RankCircuits.Cash.Proof.node qq338 qq337)
   have qq342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq340 qq339 qq341
   have qq344 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq345 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq237) qq236 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq237) RankCircuits.Cash.Proof.z qq236 qq344 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq236)
   have qq346 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq347 := @RankCircuits.Cash.Proof.right1 ℝ _ qq333 qq332 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq230) RankCircuits.Cash.Proof.z qq333 qq346 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq333)
   let qq348 := RankCircuits.Cash.Proof.node qq337 qq227
   have qq349 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq227 qq337) (@RankCircuits.Cash.Proof.aj ℝ qq7 qq225 qq348)
   let qq350 := RankCircuits.Cash.Proof.node qq225 qq348
   have qq351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq347 qq349 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq333 qq350)
   have qq352 := @RankCircuits.Cash.Proof.aj ℝ qq7 qq236 (RankCircuits.Cash.Proof.node qq333 qq350)
   have qq353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq345 qq351 qq352
   have qq355 := RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq12)
   have qq356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 2 qq355) rfl
   have qq357 := RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq7 qq80)
   have qq358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 qq357) rfl
   have qq359 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq356 qq358 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq227 qq337)
   have qq360 := RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 2 (RankCircuits.Cash.Proof.preB qq4 _ _ _ 1 33 qq29)
   have qq361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq360 rfl
   have qq362 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq359 qq361 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq348 qq225)
   have qq363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq5 _ _ _ 1 qq355) rfl
   have qq364 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq362 qq363 (@RankCircuits.Cash.Proof.ajs ℝ qq7 qq350 qq333)
   have qq365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB qq5 _ _ _ 1 1 qq357) rfl
   have qq366 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq365 qq364 qq352
   have qq368 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq369 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq370 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq51
   have qq371 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq369 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq370)
   let qq372 := RankCircuits.Cash.Proof.pre qq5 2 qq197
   let qq373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq372
   have qq374 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq371 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq370 qq373)
   let qq375 := RankCircuits.Cash.Proof.node qq370 qq373
   have qq376 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq374 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq375 qq13)
   have qq377 := @RankCircuits.Cash.Proof.azl ℝ qq7 (RankCircuits.Cash.Proof.node qq375 qq13)
   have qq378 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq368 qq376 qq377
   have qq380 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq381 := @RankCircuits.Cash.Proof.cLeaf ℝ qq7 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq382 := @RankCircuits.Cash.Proof.right0 ℝ _ qq370 qq373 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq51) RankCircuits.Cash.Proof.z qq373 qq381 (@RankCircuits.Cash.Proof.azl ℝ qq7 qq373)
   have qq383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq382 qq380 (@RankCircuits.Cash.Proof.azr ℝ qq7 qq373)
   have qq384 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq46 qq44) qq373
   have qq385 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq383 qq384
   have qq387 := Grains.Proof.step _ _ _ qq73 (@Grains.Proof.head qq4 _ 1000000 _ (@Grains.Proof.tail qq5 qq4 64 _ qq57)) 1 1 _ 0 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
   have qq388 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq57) 0 0 _ 0 qq10 qq10 qq387 rfl
   have qq389 := Grains.Proof.step _ _ _ qq19 qq20 0 2 _ 2 qq10 qq10 qq388 rfl
   have qq390 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 qq10 qq45 qq389 rfl
   have qq391 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 qq10 qq45 qq390 rfl
   have qq392 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16 0 0 _ 2048 qq10 qq45 qq391 rfl
   let qq393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
   have qq394 := Grains.Proof.repay 1000000 2048 13 qq10 qq45 (RankCircuits.Cash.Proof.node qq393 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq10))
     (Grains.Proof.b_one 1000000 rfl) qq392 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq45) rfl
   have qq396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq10) rfl
   let qq397 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq45
   have qq398 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq395 qq396 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq397 qq14)
   have qq399 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq394 qq28 qq398
   have qq400 := Grains.Proof.step _ _ _ qq73 (@Grains.Proof.head qq4 _ 1000000 _ (@Grains.Proof.tail qq5 qq4 64 _ qq57)) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast (Scale.T P.s))) rfl
   have qq401 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq57) 33 0 _ 999967 RankCircuits.Cash.Proof.eps qq10 qq400 rfl
   have qq402 := Grains.Proof.step _ _ _ qq19 qq20 2 2 _ 63997888 qq197 qq10 qq401 rfl
   have qq403 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047932416 qq372 qq45 qq402 rfl
   have qq404 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65533837312 qq372 qq45 qq403 rfl
   have qq405 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16 0 0 _ 65533837312 qq372 qq45 qq404 rfl
   have qq406 := Grains.Proof.repay 1000000 65533837312 13 qq372 qq45 (RankCircuits.Cash.Proof.node qq393 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq372))
     (Grains.Proof.b_one 1000000 rfl) qq405 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq393)
   have qq407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq7 qq372) rfl
   let qq408 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq372
   have qq409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq395 qq407 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq397 qq408)
   have qq410 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq406 qq28 qq409
   have qq411 := @RankCircuits.Cash.Proof.aLeaf ℝ qq7 qq45 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let qq412 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq45
   have qq413 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq411 (@RankCircuits.Cash.Proof.aj ℝ qq7 qq412 qq14)
   have qq414 := @RankCircuits.Cash.Proof.aj ℝ qq7 (RankCircuits.Cash.Proof.node qq412 qq14) qq408
   have qq415 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq413 qq414
   have qq416 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq399 qq410 qq415
   have qq417 := Grains.Proof.lower _ _ _ qq73 (@Grains.Proof.head qq4 _ 1000000 _ (@Grains.Proof.tail qq5 qq4 64 _ qq57))
   have qq418 := Grains.Proof.pre_pos _ 1 _ qq417 Grains.Proof.eps_pos
   have qq419 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ qq19 qq20) qq418
   have qq420 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq419 rfl
   have qq421 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq416 qq420 (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq408 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ qq412 qq14 _ qq393 _
     (@RankCircuits.Cash.Proof.aLeaf ℝ _ qq45 _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ qq393 qq14)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq408))
   have qq423 := fun (qq1 : ¬Play.debts p h + (qq2 + qq3 / qq4) / qq6 ≤ Play.earnings p q) => have qq262 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq261 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq280 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq262 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq35 rfl) qq279 :); have qq310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq280
     (RankCircuits.Cash.Proof.heqMul _ _ _ qq286 qq301) qq309 :); have qq323 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq310 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq74 rfl) qq322 :);
     have qq328 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq323 (RankCircuits.Cash.Proof.heqMul _ _ _ qq213 qq327) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq13 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq185 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ qq13 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have qq343 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq328 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ qq75 rfl) qq342 :); have qq354 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq242 qq343 qq353 :);
     have qq367 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq75 rfl) qq354 qq366 :); have qq379 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq89 qq367 qq378 :);
     have qq386 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq55 qq379 qq385 :);
     have qq422 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq386 qq421 (@RankCircuits.Cash.Proof.both ℝ _ _ qq373 _ qq408 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ qq46 qq44 qq393 qq14 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq45 _ _ (@Eq.refl Bool true)) qq11 qq102) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq372 _ _ (@Eq.refl Bool true)) qq102) :);
     (RankCircuits.Cash.Proof.hfalse qq422 :)
   exact Classical.byContradiction qq423)

end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
