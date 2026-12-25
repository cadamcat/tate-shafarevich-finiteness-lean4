-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Filing

open scoped Classical

structure Closed (s : Finset P.C.Tok) : Prop where
  good : ∀ t ∈ s, P.Good t
  down (f : P.C.Fork) (b) : f.child b ∈ s → (∀ a, f.child a ∈ s) ∧ f.src.All (· ∈ s)

theorem Closed.biUnion {ι : Type*} (s : Finset ι) (c : ι → Finset P.C.Tok)
    (hc : ∀ i ∈ s, Closed (c i)) :
    Closed (s.biUnion c) where
  good t h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    exact (hc i m).good t h
  down f b h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,d⟩ := (hc i m).down _ _ h
    exact ⟨fun j => Finset.mem_biUnion.mpr ⟨i,m,a j⟩,
      fun j => Finset.mem_biUnion.mpr ⟨i,m,d j⟩⟩

theorem Closed.insertFork {s : Finset P.C.Tok} (hs : Closed s)
    (f : P.C.Fork) (g : P.GoodFork f) (a : f.src.All (· ∈ s)) :
    Closed (s ∪ Finset.univ.image f.child) where
  good t h := by
    rcases Finset.mem_union.mp h with l|h
    · exact hs.good t l
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      exact g.child b

  down f' b h := by
    rcases Finset.mem_union.mp h with l|h
    · obtain ⟨t,d⟩ := hs.down _ _ l
      exact ⟨fun j => Finset.mem_union_left _ (t j),
        fun j => Finset.mem_union_left _ (d j)⟩
    · obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
      have eq := congrArg Catalog.Tok.view e
      rw [Catalog.Tok.view_child,Catalog.Tok.view_child] at eq
      have ef := (Prod.mk.inj (Sum.inr.inj eq)).1
      subst f'
      exact ⟨fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        fun j => Finset.mem_union_left _ (a j)⟩

theorem bi_size {ι α : Type*} [DecidableEq α] (s : Finset ι) (c : ι → Finset α)
    {n} (h : ∀ i ∈ s, (c i).card ≤ n) :
    (s.biUnion c).card ≤ s.card * n :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans_eq (by simp))

/-- Close up from one token: closed-set size bounded in terms of depth and M. -/
theorem one (t : P.C.Tok) (ht : P.Good t) :
    ∀ d, t.depth ≤ d → ∃ s, Closed s ∧ t ∈ s ∧ s.card ≤ (P.s.M ^ 2)^d := by
  have m : 1 ≤ P.s.M ^ 2 := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := P.s.M ^ 2
                                have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                have q10 := Grains.Proof.pre_pos _ 2 _ q9 Grains.Proof.eps_pos
                                let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q12 := @RankCircuits.Cash.Rules.castNatPow ℝ q11 P.s.M 2
                                have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                have q14 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.M) _ _ _ 1 1 q13
                                have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                have q17 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q12 q16) (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20
                                have q22 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q17 q21
                                have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 1) q22 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                have q25 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 2 RankCircuits.Cash.Proof.eps)
                                have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                have q28 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q31 := fun (q1 : ¬1 ≤ q2) => have q24 := (@RankCircuits.Cash.Proof.sendGap ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                  have q27 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q23 q24) q26 :);
                                  have q30 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q28 q29 :); (RankCircuits.Cash.Proof.hfalse q30 :)
                                exact Classical.byContradiction q31)
  induction t using Catalog.Tok.induction with
  | seed k =>
    intro d _
    refine ⟨{.seed k}, ⟨?_,?_⟩, by simp, by simpa using one_le_pow₀ (n := d) m⟩
    · simpa using ht
    · intro f b h
      have := congrArg Catalog.Tok.view (Finset.mem_singleton.mp h)
      simp at this

  | child f b ih =>
    intro d hd
    rw [Catalog.Fork.depth_child] at hd
    cases d with
    | zero => simp [Catalog.Fork.depth] at hd
    | succ d =>
      have g := (good_child b).mp ht
      choose s c hit bound using fun i => ih i (g.arg i) d
        (Nat.le_of_lt_succ ((f.arg_lt i).trans_le hd))
      have cs := Closed.biUnion Finset.univ s fun i _ => c i
      have arg : f.src.All (· ∈ Finset.univ.biUnion s) :=
        fun i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hit i⟩
      refine ⟨_,cs.insertFork f g arg,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)),
        (Finset.card_union_le ..).trans ((Nat.add_le_add
          (bi_size _ s (fun i _ => bound i)) Finset.card_image_le).trans ?_)⟩
      rw [Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,pow_succ]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := P.s.M
       let q3 := q2 ^ 1 * q2
       let q4 := q3 ^ (d + 1)
       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q7 : ℝ := Nat.cast q3
       let q8 := q7 ^ d
       have q10 := fun (q5 : 0 ≤ q8) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)
         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q5
       have q12 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (q2 ^ 1 :) q2
       let q13 : ℝ := Nat.cast q2
       have q14 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q13 _ _ _ 1 1 q14) rfl
       have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ q2 _) (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)))
         (@RankCircuits.Cash.Proof.normAtom ℝ q6 q13) q15
       let q17 := RankCircuits.Cash.Proof.pre q13 2 RankCircuits.Cash.Proof.eps
       have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q12 q16) q18
       have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q19 (@RankCircuits.Cash.Proof.azl ℝ _ _)
       have q22 := fun (q11 : q7 < 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q11
       have q23 := And.left (@RankCircuits.Cash.Rules.powFacts ℝ q6 q7 d)
       let q25 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
       let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
       have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q28
       have q30 := @RankCircuits.Cash.Proof.ajs ℝ q6 q26 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q29 q30
       have q33 := fun (q27 : 1 ≤ q8) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q31 q27
       have q36 := fun (q34 : q7 < 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q7 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q19
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q34
       have q37 := And.right (@RankCircuits.Cash.Rules.powFacts ℝ q6 q7 d)
       have q39 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
       have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q39
       have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
       have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q44 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
       have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44)
       have q46 := Grains.Proof.pre_pos _ 1 _ q45 Grains.Proof.eps_pos
       have q47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
         (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q6 f.n)
       let q48 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast f.n) 1 RankCircuits.Cash.Proof.eps
       have q49 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q48)
       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
       have q52 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge f.n q2 (GoodFork.n g)
       have q53 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast f.n)
       have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q55 := RankCircuits.Cash.Proof.pre q13 1 RankCircuits.Cash.Proof.eps
       let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
       have q57 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q56
       have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q13) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q54) q57
       have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
       have q60 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q25 RankCircuits.Cash.Proof.eps q25 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q25)
       have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 (@Eq.refl Bool true)
       let q62 := RankCircuits.Cash.Proof.pre q8 1 q48
       let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
       let q64 := RankCircuits.Cash.Proof.pre q13 1 q25
       let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
       have q66 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.ajs ℝ q6 q63 q65)
       have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q48) rfl
       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q55) rfl
       have q69 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q67 q68 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q70 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q65
       let q71 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
       let q72 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q65
       have q73 := @RankCircuits.Cash.Proof.aj ℝ q6 q72 (RankCircuits.Cash.Proof.node q63 q71)
       have q74 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.ajs ℝ q6 q71 q63) q73
       have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q66 q74
       have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q48) rfl
       have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q50 (@RankCircuits.Cash.Proof.aj ℝ _ q56 _)
       have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q83 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node q56 q65)
       have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q56 q65) q82 q83
       have q86 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q64 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
       let q87 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q64
       have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q86 (@RankCircuits.Cash.Proof.azl ℝ q6 q87)
       have q89 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.aj ℝ q6 q87 q71)
       have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q55) rfl
       have q92 := @RankCircuits.Cash.Proof.preL ℝ _ q13 RankCircuits.Cash.Proof.eps q25 q25 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q25)
       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q92 (@Eq.refl Bool true)
       have q94 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q25) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55) q71 q87
         (RankCircuits.Cash.Proof.node q87 q71) q91 q93 (@RankCircuits.Cash.Proof.ajs ℝ q6 q71 q87)
       have q96 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44) 1 2 _ 1 _ _ (Grains.Proof.nil q13) rfl
       have q97 := Grains.Proof.step _ _ _ q42 q43 0 0 _ 64 q55 q17 q96 rfl
       have q98 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 q55 q17 q97 rfl
       have q99 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 q55 q17 q98 rfl
       have q100 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q39 0 0 _ 65536 q55 q17 q99 rfl
       let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
       have q102 := Grains.Proof.repay 1000000 65536 13 q55 q17 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q55))
         (Grains.Proof.b_one 1000000 rfl) q100 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q103 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q17) rfl
       have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q55) rfl
       let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q17
       let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q55
       have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ q6 q106 q107)
       have q109 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q102 q103 q108
       have q110 := Grains.Proof.pre_pos _ 2 _ q45 Grains.Proof.eps_pos
       have q111 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q110 rfl
       have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q17 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.aj ℝ q6 q101 q107)
       have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q109 q111 q113
       have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q17) rfl
       have q116 := RankCircuits.Cash.Proof.preR q13 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q25)
       have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q116 rfl
       let q118 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
       let q119 := RankCircuits.Cash.Proof.pre q13 2 q25
       let q120 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q119
       have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q117 (@RankCircuits.Cash.Proof.ajs ℝ q6 q118 q120)
       have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q55) rfl
       have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) q60 rfl
       let q124 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q55
       let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q64
       have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@RankCircuits.Cash.Proof.ajs ℝ q6 q124 q125)
       have q127 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q120 q118) (RankCircuits.Cash.Proof.node q125 q124)
       have q128 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q121 q126 q127
       have q130 := RankCircuits.Cash.Proof.preR q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q48)
       have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
       have q132 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q3 d) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8)
       have q133 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q53 q132 q131
       have q134 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ _ _) q133
       have q135 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normNat ℝ q6 2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q136 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q135
       have q137 := @RankCircuits.Cash.Rules.castNatPow ℝ q6 q3 (d + 1)
       have q138 := RankCircuits.Cash.Proof.normPowOne _ _ (Eq.trans q12 q16)
       have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
       have q140 := @RankCircuits.Cash.Proof.normMul ℝ _ q8 (q7 ^ 1 :) q26 q101 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q138 q139
       have q141 := Eq.trans (@RankCircuits.Cash.Rules.powAdd ℝ q6 q7 d 1) q140
       have q142 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q137 q141) (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q144 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
       let q145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q119
       have q146 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119) (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q145 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q28 q143 q144
       have q147 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q142 q146
       have q148 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q149 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q145
       let q150 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q145
       have q151 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q145 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q150 q148 q149
       have q152 := @RankCircuits.Cash.Proof.aj ℝ q6 q150 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
       have q153 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q151 q152
       have q154 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q136 q147 q153
       have q156 := @RankCircuits.Cash.Proof.right0 ℝ _ q63 q71 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62) RankCircuits.Cash.Proof.z q71 q82 (@RankCircuits.Cash.Proof.azl ℝ q6 q71)
       have q157 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.aj ℝ q6 q72 q71)
       have q158 := @RankCircuits.Cash.Proof.aj ℝ q6 q150 (RankCircuits.Cash.Proof.node q72 q71)
       have q159 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q157 q158
       have q162 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
       have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
       have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q119) (@Eq.refl Bool true)
       let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q119
       have q166 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q165
       have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q163 q164 q166
       have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q64) (@Eq.refl Bool true)
       have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q55) rfl
       let q170 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q64
       have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@RankCircuits.Cash.Proof.aj ℝ q6 q170 q107)
       have q172 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q165) (RankCircuits.Cash.Proof.node q170 q107)
       have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q171 q172
       have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q64 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q177 := @RankCircuits.Cash.Proof.both ℝ _ q125 q124 q170 q107 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q175 q176 q144
       have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q119 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q179 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       have q180 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q165 q120 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q178 q179
       have q181 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118
       have q182 := @RankCircuits.Cash.Proof.left0 ℝ _ q120 q118 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q165) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
         (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118) q180 q181
       have q183 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118)
       have q184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q177 q183
       have q186 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44) 0 2 _ 2 _ _ (Grains.Proof.nil q13) rfl
       have q187 := Grains.Proof.step _ _ _ q42 q43 0 0 _ 128 RankCircuits.Cash.Proof.eps q17 q186 rfl
       have q188 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 4096 RankCircuits.Cash.Proof.eps q17 q187 rfl
       have q189 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 131072 RankCircuits.Cash.Proof.eps q17 q188 rfl
       have q190 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q39 0 0 _ 131072 RankCircuits.Cash.Proof.eps q17 q189 rfl
       have q191 := Grains.Proof.repay 1000000 131072 13 RankCircuits.Cash.Proof.eps q17 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q101) (Grains.Proof.b_one 1000000 rfl) q190 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q101)
       have q192 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q106
       have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 2, 0⟩) q14 rfl
       have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q104 q192
       have q195 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q191 q103 q194
       have q196 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q195 q111 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q106 _ q101 _ q112 (@RankCircuits.Cash.Proof.aj ℝ _ _ q101))
       have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q197 q198 q144
       have q203 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
       have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨0, 1, 0⟩) q14 rfl
       have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q17) rfl
       have q206 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q17)
       have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q204 q205 q206
       have q208 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q191 q203 q207
       have q209 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q110 rfl
       have q210 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q101
       have q211 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q17 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
       have q212 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q211 q210
       have q213 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q208 q209 q212
       have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q28 q198 q144
       have q216 := fun (q202 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q118)) =>
         have q215 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q202 q213 q214 :); (RankCircuits.Cash.Proof.hfalse q215 :)
       have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q17) rfl
       have q222 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
       have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q225 := fun (q219 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt q118) => have q221 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q110 rfl) q219 q220 :);
         have q224 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q221 q222 q223 :); (RankCircuits.Cash.Proof.hfalse q224 :)
       have q226 := fun (q1 : (¬f.n * q3 ^ d + 2 ≤ q4 :)) => have q155 := (RankCircuits.Cash.Proof.certify _ _ _ _ q154 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ q4 _ (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.negLE ℕ _ _ q4 q1)) :);
         have q218 := (fun (q24 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q26) => have q51 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24 q47 q50 :); have q81 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24
         (RankCircuits.Cash.Proof.certify _ _ _ _ q58 q52) q66 :); have q201 := (fun (q38 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q26)) => have q76 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 (RankCircuits.Cash.Proof.certify _ _ _ _ q58 q52) q75 :);
         have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 q76 (@RankCircuits.Cash.Proof.right1 ℝ _ q72 _ _ q71 _ (@RankCircuits.Cash.Proof.right0 ℝ _ q63 q71 _ _ q71
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q62 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q71)) (@RankCircuits.Cash.Proof.aj ℝ _ q72 q71)) :); have q80 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q47 q79 :);
         have q85 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q81 q84 :);
         have q90 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 q85 q89 :); have q95 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
         (⟨1, 0, 0⟩) _ q46 rfl) q90 q94 :); have q129 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q95 q114 q128 :);
         have q160 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q155 q76 q159 :); have q161 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q160 q85
         (@RankCircuits.Cash.Proof.left1 ℝ _ q150 _ _ _ _ q89 (@RankCircuits.Cash.Proof.aj ℝ _ q150 _)) :); have q174 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q161 q162 q173 :);
         have q185 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 q174 q184 :);
         have q200 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q196 q199 :); (RankCircuits.Cash.Proof.hfalse q200 :) :); (Or.elim (Or.imp q33 q36
         (And.right q37)) q201 q216 :) :); (Or.elim (Or.imp q10 q22 q23) q218 q225 :)
       exact Classical.byContradiction q226)

/-- Include any small set of good tokens in a cabinet. -/
theorem cabinet (u : Finset P.C.Tok)
    (small : u.card ≤ P.s.T)
    (g : ∀ t ∈ u, P.Good t) :
    ∃ C : P.Cabinet, u ⊆ C.tokens := by
  choose s c hit bound using fun t : {t // t ∈ u} =>
    one _ (g t.1 t.2) _ (g t.1 t.2).2
  have cs := Closed.biUnion u.attach s fun t _ => c t
  refine ⟨⟨_,?_,fun h => cs.good _ h,fun h => cs.down _ _ h⟩,?_⟩

  · refine (bi_size _ s (fun t _ => bound t)).trans ?_
    rw [Finset.card_attach,pow_right_comm]
    change u.card * P.s.T^2 ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.T P.s
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 (Finset.card u) (q2 ^ 2 :)
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Finset.card u))
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q7 := RankCircuits.Cash.Proof.preB (Nat.cast q2) _ _ _ 1 1 q6
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
     have q10 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 2) q9
     have q11 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card u)) 1 RankCircuits.Cash.Proof.eps)
     have q12 := RankCircuits.Cash.Proof.preR (Nat.cast q2) _ _ _ 2 q11
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 q10 q13
     have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q2)
     have q16 := RankCircuits.Cash.Proof.preB (Nat.cast q2) _ _ _ 2 1 q6
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 q15 q17
     have q19 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 q2 3) q18
     have q20 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 3 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
     have q25 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q2 ^ 3)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q20 q24
     have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q4 q14) q25 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q28 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Finset.card u) q2 small
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card u)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (Nat.cast (Finset.card u)) 1 RankCircuits.Cash.Proof.eps))
     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q29) q30
     have q32 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q32
     have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q36 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q37 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q37)
     have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q37))
     have q40 := Grains.Proof.pre_pos _ 2 _ q39 Grains.Proof.eps_pos
     have q41 := RankCircuits.Cash.Proof.preB (Nat.cast q2) _ _ _ 1 2 q6
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
     have q44 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 2 (RankCircuits.Cash.Proof.pre (Nat.cast (Finset.card u)) 1 RankCircuits.Cash.Proof.eps)))
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 3 RankCircuits.Cash.Proof.eps))
     have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q42 q44
     have q46 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q31 q28) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q40 rfl) q45
     have q48 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q51 := fun (q1 : (¬Finset.card u * q2 ^ 2 ≤ q2 ^ 3 :)) => have q27 := (RankCircuits.Cash.Proof.certify _ _ _ _ q26 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
       have q47 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 q46 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q23) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q50 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q47 q48 q49 :); (RankCircuits.Cash.Proof.hfalse q50 :)
     exact Classical.byContradiction q51)
  · exact fun t h => Finset.mem_biUnion.mpr
      ⟨⟨t,h⟩,Finset.mem_attach _ _,hit ⟨t,h⟩⟩

end Filing
end OAI.NumberTheory.EllipticRank.Inv.Palette
