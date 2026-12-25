-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Plenty

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Preserves plenty (through specified radii), and never increases cold or
wire over lots of plenty (size within target radius). We use both additive-radius steps and exact
preservation at smaller radii (when minting a whole layer). -/
structure Preserves (w : P.Wallet) (s : ℝ) (w' : P.Wallet) (t : ℝ) : Prop where
  le : t ≤ s
  plenty {k} : w.Plenty s k → w'.Plenty t k
  cold {A : Cold P} : w.Rich s A.slots → (A.slots.size : ℝ) ≤ t →
    w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} {x : Bundle P.W (K.prod I)} {i : Bundle P.W I} :
    w.Rich s (x.slots.prod i.slots) → ((x.slots.prod i.slots).size : ℝ) ≤ t →
    w'.wire x i ≤ w.wire x i

variable {w' w'' : P.Wallet} {d e s t u : ℝ} {l m : P.Lot}

theorem Preserves.rich (h : w.Preserves s w' t) (g : w.Rich s l) : w'.Rich t l :=
  g.map fun _ => h.plenty

theorem preserves_self (w : P.Wallet) (h : t ≤ s) : w.Preserves s w t where
  le := h
  plenty g := g.mono h
  cold _ _ := le_rfl
  wire _ _ := le_rfl

theorem Preserves.trans (h : w.Preserves s w' t) (h' : w'.Preserves t w'' u) :
    w.Preserves s w'' u where
  le := h'.le.trans h.le
  plenty g := h'.plenty (h.plenty g)

  cold g sz := (h'.cold (h.rich g) sz).trans (h.cold g (sz.trans h'.le))
  wire g sz := (h'.wire (h.rich g) sz).trans (h.wire g (sz.trans h'.le))

theorem Move.preserves (mv : w.Move l w') (has : w.Has l) (le : t ≤ s)
    (spare : ∀ k, w.Plenty s k → ¬k.Native → t + needs l k ≤ w.shelf k) :
    w.Preserves s w' t := by
  have pair {m} (r : w.Rich s m) (sz : (m.size : ℝ) ≤ t) : w.Has (l.prod m) := by
    intro k nk
    rw [needs_prod]
    by_cases e : needs m k = 0
    · rw [e,add_zero]; exact has k nk
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := needs m k
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (SlotList.size m) (@needs_le_size P m k)
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size m))
     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q2)
     let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q9 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size m)) 1 RankCircuits.Cash.Proof.eps
     have q10 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q8) q10
     have q12 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
     have q13 := @RankCircuits.Cash.Rules.castNatAdd ℝ q3 (needs l k) q2
     have q14 := Eq.trans q13 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q6 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (w.shelf k))
     have q16 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q15 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q18 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps
     have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q17 q19 q20
     have q22 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast (w.shelf k)) RankCircuits.Cash.Proof.eps) _ _ q16 q21
     let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q24 := @RankCircuits.Cash.Proof.ajs ℝ q3 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q25 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q23
     let q26 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps
     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q28 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.aj ℝ q3 q25 q27)
     let q29 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     have q30 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q25 q27) q29
     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q22 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q28 q30)
     have q33 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q23 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q23 q17
       (@RankCircuits.Cash.Proof.azl ℝ q3 q23)
     have q34 := @RankCircuits.Cash.Proof.right0 ℝ _ q25 q27 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q23 (RankCircuits.Cash.Proof.node q23 q27) q33 (@RankCircuits.Cash.Proof.aj ℝ q3 q23 q27)
     have q35 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q23 q27) q29
     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q39 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) q38
     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 t) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q37) q39
     have q41 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 sz
     have q42 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (needs l k))
     have q43 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) q27
     have q44 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 t) q42 q43
     have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q45 q46 q20
     let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q49 := @RankCircuits.Cash.Proof.aj ℝ q3 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))
     let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q51 := @RankCircuits.Cash.Proof.aj ℝ q3 q50 (RankCircuits.Cash.Proof.node q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)))
     have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 (RankCircuits.Cash.Proof.normNeg _ _ _ q44 q47) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q49 q51)
     have q53 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 (spare _ (Rich.key r (Nat.pos_of_ne_zero e)) nk)
     have q54 := @RankCircuits.Cash.Proof.left1 ℝ _ q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q38 q46 (@RankCircuits.Cash.Proof.azr ℝ q3 q38)
     have q55 := @RankCircuits.Cash.Proof.right1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))) q38 (RankCircuits.Cash.Proof.node q48 q38) q54 (@RankCircuits.Cash.Proof.aj ℝ q3 q48 q38)
     have q56 := @RankCircuits.Cash.Proof.aj ℝ q3 q50 (RankCircuits.Cash.Proof.node q48 q38)
     have q57 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q41 q53 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q55 q56)
     have q60 := fun (q1 : ¬needs l k + q2 ≤ w.shelf k) => have q32 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) (w.shelf k) (needs l k + q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q36 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q12 (RankCircuits.Cash.Proof.certify _ _ _ _ q31 q32) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q34 q35) :);
       have q58 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q36 q57 (@RankCircuits.Cash.Proof.both ℝ _ _ q29 q50 _ q23 q38 _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q23 q27 q50 _ q23 q45 (@RankCircuits.Cash.Proof.azr ℝ _ q23)) (@RankCircuits.Cash.Proof.right0 ℝ _ q48 q38 q29 _ q38 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ rfl)
       (@RankCircuits.Cash.Proof.azl ℝ _ q38)) (@RankCircuits.Cash.Proof.aj ℝ _ q23 q38)) :); have q59 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q11 q4) q58
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q23 q38 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q37 q20) :); (RankCircuits.Cash.Proof.hfalse q59 :)
     exact Classical.byContradiction q60)
  exact {
    le := le
    plenty := fun {k} h => ⟨h.hero,fun nk => by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q3 := @RankCircuits.Cash.Rules.castNatAdd ℝ q2 (w'.shelf k) (needs l k)
                                                 have q4 := Eq.trans q3 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                   (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                                 have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w.shelf k))
                                                 have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w'.shelf k)) 1 RankCircuits.Cash.Proof.eps))
                                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps))
                                                 have q8 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps))
                                                   (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w'.shelf k)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q9 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q7 q8)
                                                 have q10 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (w.shelf k) (w'.shelf k + needs l k) (shelf mv k)
                                                 have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w'.shelf k))
                                                 have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w'.shelf k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q13 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                   (RankCircuits.Cash.Proof.pre (Nat.cast (w'.shelf k)) 1 RankCircuits.Cash.Proof.eps))
                                                 have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 t) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q12) q13
                                                 have q16 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (needs l k))
                                                 have q17 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 t) q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q20 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                 have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20
                                                 have q22 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps))
                                                   (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)))
                                                 have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q17 q21) q22
                                                 have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (spare _ h nk)
                                                 have q27 := fun (q1 : ¬t ≤ Nat.cast (w'.shelf k)) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                   have q25 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q15 q24 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q19
                                                   (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                   have q26 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q9 q10) q25 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18
                                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q20) q20) :); (RankCircuits.Cash.Proof.hfalse q26 :)
                                                 exact Classical.byContradiction q27)⟩
    cold := fun r sz => mv.cold _ (pair r sz)
    wire := fun r sz => mv.wire _ _ (pair r sz)
  }

/-- Consuming only far more abundant ports preserves exactly at a smaller radius. -/
theorem Move.preserves_rich (mv : w.Move l w') (has : w.Has l) (r : w.Rich s l)
    (low : t + l.size ≤ s) :
    w.Preserves t w' t := by
  refine mv.preserves has le_rfl (fun k p nk => ?_)
  by_cases e : needs l k = 0
  · simpa [e] using p.le nk
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (needs l k) (SlotList.size l) (@needs_le_size P l k)
   have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size l))
   have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (needs l k))
   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps))
   have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) q7
   have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w.shelf k))
   have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s) q10
   have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 (Plenty.le (Rich.key r (Nat.pos_of_ne_zero e)) nk)
   have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 t) q5 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps))
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q15) q16
   have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 t) q4 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
   have q25 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
     (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))
   have q26 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre t 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)))
   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q24) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q25 q26)
   have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 low
   have q31 := fun (q1 : ¬t + Nat.cast (needs l k) ≤ Nat.cast (w.shelf k)) => have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q19 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q13 q18 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q29 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q19 q28 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q21
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q30 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q8 q3) q29 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q22 q23) :); (RankCircuits.Cash.Proof.hfalse q30 :)
   exact Classical.byContradiction q31)

/-- Forward transition: preserves at all radii allowing additive loss d. -/
structure Gap (w : P.Wallet) (d : ℝ) (w' : P.Wallet) : Prop where
  nn : 0 ≤ d
  preserves {s t : ℝ} : t + d ≤ s → w.Preserves s w' t

theorem gap_refl (w : P.Wallet) : w.Gap 0 w :=
  ⟨le_rfl, fun le => w.preserves_self (by rwa [add_zero] at le)⟩

theorem Gap.trans (h : w.Gap d w') (g : w'.Gap e w'') :
    w.Gap (d+e) w'' where
  nn := add_nonneg h.nn g.nn
  preserves {s t} le :=
    (h.preserves (t := t+e) (by (set_option backward.isDefEq.respectTransparency false in
                                 have q4 := fun (q1 : ¬t + e + d ≤ s) => have q2 : (s : ℝ) < (t + e + d) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination le + q2 : (0 : ℝ) < 0) :)
                                 exact Classical.byContradiction q4))).trans (g.preserves le_rfl)

theorem Gap.mono (h : w.Gap d w') (de : d ≤ e) : w.Gap e w' :=
  ⟨h.nn.trans de, fun le => h.preserves (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2
                                             have q4 := fun (q1 : ¬qi2 + d ≤ qi1) => have q2 : (qi1 : ℝ) < (qi2 + d) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination de + q2 + le : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q4))⟩

theorem Gap.zero_trans (h : w.Gap 0 w') (g : w'.Gap 0 w'') : w.Gap 0 w'' := by
  simpa using h.trans g

theorem Gap.zero_preserves (h : w.Gap 0 w') (s : ℝ) : w.Preserves s w' s :=
  h.preserves (add_zero s).le

/-- Move costs at most lot size in gap. -/
theorem Move.gap (mv : w.Move l w') (h : w.Has l) : w.Gap l.size w' where
  nn := Nat.cast_nonneg _
  preserves le := mv.preserves h (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q2 := @Nat.cast_nonneg _ _ _ Real.instIsOrderedRing (SlotList.size l)
                                      have q6 := fun (q1 : ¬qi2 ≤ qi1) => have q3 : (0 : ℝ) ≤ (Nat.cast (SlotList.size l)) := (q2 :); have q4 : (qi1 : ℝ) < qi2 := ((not_le.mp q1) :);
                                        (lt_irrefl _ (by linear_combination q3 + le + q4 : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction q6))
    (fun k p nk => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2
                       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q3 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (needs l k) (SlotList.size l) (@needs_le_size P l k)
                       have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (SlotList.size l))
                       have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (needs l k))
                       have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q7 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                         (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps))
                       have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) q7
                       have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w.shelf k))
                       have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre qi1 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi1) q10
                       have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 (Plenty.le p nk)
                       have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi2) q5 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q16 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps))
                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                         (w.shelf k)) 1 RankCircuits.Cash.Proof.eps))
                       have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q15) q16
                       have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi2) q4 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q23 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                       have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
                       have q25 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi1 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                         (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))
                       have q26 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi1 1 RankCircuits.Cash.Proof.eps)))
                       have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi1) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q24) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q25 q26)
                       have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 le
                       have q31 := fun (q1 : ¬qi2 + Nat.cast (needs l k) ≤ Nat.cast (w.shelf k)) => have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q19 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q13 q18 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q29 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q19 q28 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q30 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q8 q3) q29
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q22 q23) :); (RankCircuits.Cash.Proof.hfalse q30 :)
                       exact Classical.byContradiction q31))

/-- Actual-cargo moves use special lots, so cost zero in gap. -/
theorem Move.gap_special (mv : w.Move l w') (h : w.Has l) (sp : Special l) :
    w.Gap 0 w' where
  nn := le_rfl
  preserves le := mv.preserves h (by rwa [add_zero] at le) (fun k p nk => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := @RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (needs l k) 0 (Special.unused sp nk (Plenty.hero p))
     have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (needs l k))
     have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps))
     have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q5) q6
     have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (w.shelf k))
     have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre qi1 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi1) q9
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 q10 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (Plenty.le p nk)
     have q13 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi2) q4 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (w.shelf k)) 1 RankCircuits.Cash.Proof.eps))
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q8 q14) q15
     have q19 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps))
     have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi2) (@RankCircuits.Cash.Proof.normZero ℝ q2) q19
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qi1 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre qi2 1 RankCircuits.Cash.Proof.eps))
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 qi1) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q21) q22
     have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 le
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast (needs l k)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := fun (q1 : ¬qi2 + Nat.cast (needs l k) ≤ Nat.cast (w.shelf k)) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q18 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q12 q17 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q25 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q18 q24 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q21
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q27 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
       (RankCircuits.Cash.Proof.certify _ _ _ _ q7 q3) q25 q26 :); (RankCircuits.Cash.Proof.hfalse q27 :)
     exact Classical.byContradiction q28))

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
