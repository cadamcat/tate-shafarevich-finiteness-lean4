-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.IPC.Collect
public import OAI.NumberTheory.EllipticRank.IPC.Estimate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

namespace Arm.Loaded

lemma deal (h : A.Loaded T) (g : S.Draft T A.x) :
    A.cut.Deal S T A.x := ⟨g,rfl,h.sound⟩

lemma estimate (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has (a.slots.prod ((k.prod i).slots.prod b.slots))) :
    (A.cut.post T).wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [Bundle.slots_prod] at has
  obtain ⟨U,x,o,u⟩ := (h.deal g).side has
  have p := (h.deal g).pair o
  obtain ⟨y,ub,d,rfl⟩ := x.unpair
  obtain ⟨uk,ui,f,rfl⟩ := y.unpair
  rw [Draw.pair_box] at d
  rw [Draw.pair_box,Draw.pair_box] at u
  let J : Trio A b k i := ⟨ub,uk,ui,
    d.symm.mono_right Finset.subset_union_left,
    d.symm.mono_right Finset.subset_union_right,f⟩
  obtain ⟨⟨r,s⟩,v⟩ : (uk.box ⊆ A.cut.keep U ∧ ui.box ⊆ A.cut.keep U) ∧
      ub.box ⊆ A.cut.keep U := by simpa only [Finset.union_subset_iff] using u
  have z : J.Runs U := ⟨h.reload p.pre.sound p.toFeasible,v,r,s⟩
  exact z.estimate p

lemma spent (h : A.Loaded T) (g : S.Draft T A.x) :
    (A.cut.post T).wallet.spent ≤ S.wallet.spent + a.slots.total toll -
      S.wallet.q.rebate P.s.B a + P.s.G * P.s.fee (K.prod I).vol := by
  have i := h.rebate g.toModel
  unfold purse at i
  apply le_trans (h.deal g).spent
  unfold Lot.bill
  linarith only [i]

private lemma overhead (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I) :
    we b + 26 * P.s.fee I.vol ≤
      P.s.G * (we a + we b + we k + we i + P.s.fee (K.prod I).vol) := by
  rw [Shape.vol_prod]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 24)
   let q3 := we b + 26 * Scale.fee P.s (Shape.vol I)
   let q4 : ℝ := Nat.cast P.s.G
   let q5 := Shape.vol K + Shape.vol I
   let q6 := q4 * (we a + we b + we k + we i + Scale.fee P.s q5)
   let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q9 := Cash.Proof.pre (we i) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (we i)) q8 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@we_nn P I i)
   have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
   have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))
   have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
   have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
   have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)))
   have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
   have q25 := Grains.Proof.pre_pos _ 1 _ q24 Grains.Proof.eps_pos
   have q26 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q16 q17) q25
   let q27 := Scale.H P.s
   have q28 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q9)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q28) (@Eq.refl Bool true)
   have q30 := Cash.Proof.hmul _ _ _ _ _ q12 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q29
   let q31 := Cash.Proof.pre (we b) 1 Cash.Proof.eps
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (we b)) q8 (@Cash.Proof.azr ℝ q7 q32)
   have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (@we_nn P (Shape.prod K I) b)
   have q35 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23) 1 1 _ 0 _ _ (Grains.Proof.nil q27) rfl
   let q36 := Cash.Proof.pre q27 1 Cash.Proof.eps
   have q37 := Grains.Proof.step _ _ _ q21 q22 0 0 _ 0 q36 q36 q35 rfl
   have q38 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))) 0 0 _ 0 q36 q36 q37 rfl
   have q39 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18)) 0 0 _ 0 q36 q36 q38 rfl
   have q40 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 0 0 _ 0 q36 q36 q39 rfl
   have q41 := Grains.Proof.step _ _ _ q16 q17 0 1 _ 1 q36 q36 q40 rfl
   let q42 := Cash.Proof.pre q4 1 q36
   have q43 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q36 q42 q41 rfl
   have q44 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q36 q42 q43 rfl
   have q45 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 1024 q36 q42 q44 rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
   have q47 := Grains.Proof.repay 1000000 1024 13 q36 q42 (Cash.Proof.node q46 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q36)) (Grains.Proof.b_one 1000000 rfl) q45 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q48 := @Cash.Proof.hpos ℝ q7 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q7 q42) rfl
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
     (@Cash.Proof.epsR ℝ q7 q36) rfl
   have q51 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q52 := Cash.Proof.hmul _ _ _ _ _ q47 q48 (Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51)
   have q53 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q26 rfl
   have q54 := @Cash.Proof.aLeaf ℝ q7 q42 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.aj ℝ q7 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q56 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q52 q53 (Cash.Proof.left0 _ _ _ _ _ q54 q55)
   have q57 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q31)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q57) (@Eq.refl Bool true)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
   let q60 := Cash.Proof.pre q27 1 q31
   let q61 := Cash.Proof.pre q4 1 q60
   have q62 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
   have q63 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q34 q56 (Cash.Proof.mulR _ _ _ _ _ _ q58 q59 q62)
   let q64 := Cash.Proof.pre (we k) 1 Cash.Proof.eps
   have q65 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
   have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (we k)) q8 q65
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (@we_nn P K k)
   have q68 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q64)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q68) (@Eq.refl Bool true)
   have q70 := Cash.Proof.hmul _ _ _ _ _ q67 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q69
   have q71 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   let q72 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
   have q73 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol I)) q8 q73
   have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (@Shape.vol_nonneg P.g I)
   have q76 := @Cash.Proof.hpos ℝ q7 (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q7 q42) rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 26, 0⟩)
     (@Cash.Proof.epsR ℝ q7 q36) rfl
   have q79 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q42) (Cash.Proof.leaf ⟨0, 26, 0⟩ q36)
   have q80 := Cash.Proof.hmul _ _ _ _ _ q47 q76 (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
   have q81 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999987, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q26 rfl
   have q82 := @Cash.Proof.aLeaf ℝ q7 q42 (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999987, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.aj ℝ q7 q46 (Cash.Proof.leaf ⟨0, 26, 0⟩ q36)
   have q84 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q80 q81 (Cash.Proof.left0 _ _ _ _ _ q82 q83)
   have q85 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q72)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q85) (@Eq.refl Bool true)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 26, 0⟩) (⟨0, 26, 0⟩) q85 rfl
   let q88 := Cash.Proof.pre q27 1 q72
   let q89 := Cash.Proof.pre q4 1 q88
   have q90 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.leaf ⟨0, 26, 0⟩ q88)
   have q91 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q75 q84 (Cash.Proof.mulR _ _ _ _ _ _ q86 q87 q90)
   let q92 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q93 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92)
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (we a)) q8 q93
   have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 (@we_nn P (Shape.prod K I) a)
   have q96 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q92)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 65 q96) (@Eq.refl Bool true)
   have q98 := Grains.Proof.pre_pos _ 65 _ (Grains.Proof.lower _ _ _ q16 q17) q25
   have q99 := Cash.Proof.hmul _ _ _ _ _ q95 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q98 rfl) q97
   let q100 := Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps
   have q101 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol K)) q8 q101
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (@Shape.vol_nonneg P.g K)
   have q104 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q100)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q104) (@Eq.refl Bool true)
   have q106 := Cash.Proof.hmul _ _ _ _ _ q103 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q105
   let q107 := q4 ^ 64
   let q108 := Cash.Proof.pre q107⁻¹ 1 Cash.Proof.eps
   have q109 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q108)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
   have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q7 (q107⁻¹)) q110
   have q112 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Shape.vol I) q107) q111
   have q113 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (q27⁻¹)) q112 (@Cash.Proof.aj ℝ _ _ _)
   let q114 := Cash.Proof.pre q27⁻¹ 1 Cash.Proof.eps
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q114) rfl
   let q116 := Cash.Proof.pre (Shape.vol I) 1 q108
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q116) (@Eq.refl Bool true)
   let q118 := Cash.Proof.leaf ⟨26, 0, 0⟩ q114
   let q119 := Cash.Proof.leaf ⟨26, 0, 0⟩ q116
   have q120 := Cash.Proof.mulR _ _ _ _ _ _ q115 q117 (@Cash.Proof.aj ℝ q7 q118 q119)
   have q121 := Cash.Proof.normMul _ (Scale.dust P.s + Shape.vol I / q107) _ _ _ (@Cash.Proof.normNat ℝ q7 26) q113 q120
   have q122 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (we b)) q121 (@Cash.Proof.right1 ℝ _ q118 q119 q32 _ _ (@Cash.Proof.aj ℝ _ q32 q119) (@Cash.Proof.aj ℝ _ q118 _))
   have q123 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q32 _ (@Cash.Proof.normAtom ℝ q7 (we a)) (@Cash.Proof.normAtom ℝ q7 (we b)) (@Cash.Proof.aj ℝ _ _ q32))
     (@Cash.Proof.normAtom ℝ q7 (we k)) (@Cash.Proof.left0 ℝ _ _ q32 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q32))) (@Cash.Proof.normAtom ℝ q7 (we i)) (@Cash.Proof.left1 ℝ _ _ q32 _ _ _ (@Cash.Proof.aj ℝ _ q32 _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q100) (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
   have q125 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol K)) (@Cash.Proof.normAtom ℝ q7 (Shape.vol I)) q124
   have q126 := Cash.Proof.preL (Shape.vol K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q108)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
   let q128 := Cash.Proof.pre (Shape.vol K) 1 q108
   have q129 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q128) (Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
   have q130 := Cash.Proof.normMul _ _ _ _ _ q125 (@Cash.Proof.normAtom ℝ q7 (q107⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q127 q110 q129)
   have q131 := Eq.trans (@Cash.Rules.div_rule ℝ q7 q5 q107) q130
   have q132 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (q27⁻¹)) q131 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := Cash.Proof.normAdd _ (Scale.dust P.s + q5 / q107) _ _ _ q123 q132 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ q32 _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ q32 _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q134 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q114)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
   have q136 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q64)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
   let q138 := Cash.Proof.pre q4 1 q114
   let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
   let q140 := Cash.Proof.pre q4 1 q64
   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
   have q142 := Cash.Proof.mulR _ _ _ _ _ _ q135 q137 (@Cash.Proof.ajs ℝ q7 q139 q141)
   have q143 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q92)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   let q145 := Cash.Proof.pre q4 1 q92
   have q146 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q145) (Cash.Proof.node q141 q139)
   have q147 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q31)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
   have q149 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q116)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   let q151 := Cash.Proof.pre q4 1 q31
   let q152 := Cash.Proof.pre q4 1 q116
   have q153 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q151) (Cash.Proof.leaf ⟨1, 0, 0⟩ q152)
   have q154 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q128 q128 1 (@Cash.Proof.epsL ℝ q7 q128)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
   have q156 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
   let q158 := Cash.Proof.pre q4 1 q128
   let q159 := Cash.Proof.pre q4 1 q9
   have q160 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q158) (Cash.Proof.leaf ⟨1, 0, 0⟩ q159)
   have q161 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q148 q150 q153) (Cash.Proof.mulR _ _ _ _ _ _ q155 q157 q160) (@Cash.Proof.aj ℝ _ _ _)
   have q162 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q144 q142 q146) q161 (@Cash.Proof.ajs ℝ _ _ _)
   have q163 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q133 q162
   have q164 := @Cash.Proof.cLeaf ℝ q7 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := @Cash.Proof.cLeaf ℝ q7 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q152) (Cash.Proof.leaf ⟨1, 0, 0⟩ q151) (Cash.Proof.leaf ⟨0, 1, 0⟩ q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q151) Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q165
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q167 := @Cash.Proof.cLeaf ℝ q7 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.cLeaf ℝ q7 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q159
   have q171 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q158) (Cash.Proof.leaf ⟨1, 0, 0⟩ q159) q169 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q167 q168 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q172 := Cash.Proof.both _ _ _ _ _ _ _ q166 q171 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q173 := @Cash.Proof.cLeaf ℝ q7 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q174 := @Cash.Proof.cLeaf ℝ q7 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := @Cash.Proof.cLeaf ℝ q7 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q176 := @Cash.Proof.both ℝ _ q141 q139 (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) (Cash.Proof.leaf ⟨0, 1, 0⟩ q138) Cash.Proof.z Cash.Proof.z Cash.Proof.z q174 q175 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q173 q176 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q172 q177 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q179 := Cash.Proof.node q118 q169
   have q180 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q118 q169) (@Cash.Proof.aj ℝ q7 q179 q170)
   let q181 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q151)
   let q182 := Cash.Proof.node q179 q170
   have q183 := Cash.Proof.right1 _ _ _ _ _ q180 (@Cash.Proof.aj ℝ q7 q181 q182)
   let q184 := Cash.Proof.leaf ⟨0, 1, 0⟩ q145
   let q185 := Cash.Proof.node q184 q119
   have q186 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q119 q184) (@Cash.Proof.aj ℝ q7 q32 q185)
   let q187 := Cash.Proof.node q32 q185
   let q188 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) (Cash.Proof.leaf ⟨0, 1, 0⟩ q138)
   have q189 := Cash.Proof.right0 _ _ _ _ _ q186 (@Cash.Proof.aj ℝ q7 q187 q188)
   have q190 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q181 q182) (Cash.Proof.node q187 q188)
   have q191 := Cash.Proof.normSub q3 _ _ _ _ q122 (Cash.Proof.normNeg q6 _ _ q163 q178) (Cash.Proof.both _ _ _ _ _ _ _ q183 q189 q190)
   have q193 := @Cash.Proof.preB ℝ _ q4 q116 Cash.Proof.eps q116 1 64 (@Cash.Proof.epsR ℝ q7 q116)
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q193 (@Eq.refl Bool true)
   have q195 := Cash.Proof.preB q4 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q7 q31)
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q195 rfl
   let q197 := Cash.Proof.pre q4 65 q116
   let q198 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q31)
   have q199 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q197) q198
   have q200 := Cash.Proof.preR q4 _ _ _ 64 (@Cash.Proof.epsR ℝ q7 q114)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) q200 rfl
   have q202 := @Cash.Proof.preB ℝ _ q4 q128 Cash.Proof.eps q128 1 64 (@Cash.Proof.epsR ℝ q7 q128)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q202 (@Eq.refl Bool true)
   let q204 := Cash.Proof.leaf ⟨26, 0, 0⟩ (Cash.Proof.pre q4 64 q114)
   let q205 := Cash.Proof.pre q4 65 q128
   let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q205
   have q207 := Cash.Proof.mulL _ _ _ _ _ _ q201 q203 (@Cash.Proof.aj ℝ q7 q204 q206)
   have q208 := Cash.Proof.preB q4 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q7 q9)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q208 rfl
   let q210 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q9)
   have q211 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q204 q206) q210
   have q212 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q194 q196 q199) (Cash.Proof.mulL _ _ _ _ _ _ q207 q209 q211) (@Cash.Proof.aj ℝ _ _ _)
   have q213 := Cash.Proof.preR q4 _ _ _ 64 (@Cash.Proof.epsR ℝ q7 q31)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := Cash.Proof.preB q4 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q7 q92)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q215 rfl
   have q217 := Cash.Proof.preR q4 _ _ _ 64 (@Cash.Proof.epsR ℝ q7 q116)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) q217 rfl
   let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q92)
   let q220 := Cash.Proof.pre q4 64 q116
   let q221 := Cash.Proof.leaf ⟨26, 0, 0⟩ q220
   have q222 := Cash.Proof.mulL _ _ _ _ _ _ q216 q218 (@Cash.Proof.aj ℝ q7 q219 q221)
   let q223 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 64 q31)
   let q224 := Cash.Proof.node q219 q221
   have q225 := Cash.Proof.mulL _ _ _ _ _ _ q214 q222 (@Cash.Proof.aj ℝ q7 q223 q224)
   have q226 := Cash.Proof.preB q4 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q7 q64)
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q226 rfl
   have q228 := Cash.Proof.preB q4 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q7 q114)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q228 rfl
   let q230 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q64)
   let q231 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q114)
   have q232 := Cash.Proof.mulL _ _ _ _ _ _ q227 q229 (@Cash.Proof.aj ℝ q7 q230 q231)
   let q233 := Cash.Proof.node q230 q231
   have q234 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q223 q224) q233
   have q235 := Cash.Proof.mulL _ _ _ _ _ _ q212 (Cash.Proof.mulL _ _ _ _ _ _ q225 q232 q234) (@Cash.Proof.aj ℝ _ _ _)
   have q237 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 rfl
   have q239 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q4 _ (@Cash.Proof.normAtom ℝ q7 q4)) q238
   have q240 := Cash.Proof.preB q4 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 rfl
   have q242 := Cash.Proof.preB q4 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   have q244 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q239 q241) q243
   have q245 := Cash.Proof.preB q4 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 rfl
   have q247 := Cash.Proof.preB q4 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
   have q249 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q244 q246) q248
   have q250 := Cash.Proof.preB q4 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
   have q252 := Cash.Proof.preL q4 _ _ _ 64 (@Cash.Proof.epsL ℝ q7 q108)
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
   have q254 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 64 q108)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q255 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q249 q251) (@Cash.Proof.normAtom ℝ q7 (q107⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q71 rfl) q253 q254
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 26, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q72) rfl
   let q257 := Cash.Proof.pre q4 1 q72
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q257) (@Eq.refl Bool true)
   let q259 := Cash.Proof.pre q4 1 q100
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q259) (@Eq.refl Bool true)
   let q261 := Cash.Proof.leaf ⟨0, 1, 0⟩ q257
   let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q259
   have q263 := Cash.Proof.mulR _ _ _ _ _ _ q258 q260 (@Cash.Proof.aj ℝ q7 q261 q262)
   let q264 := Cash.Proof.leaf ⟨26, 0, 0⟩ q72
   have q265 := @Cash.Proof.aj ℝ q7 q264 (Cash.Proof.node q261 q262)
   have q266 := @Cash.Proof.preR ℝ _ (Shape.vol I) q108 Cash.Proof.eps q108 1 (@Cash.Proof.epsR ℝ q7 q108)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 26, 0⟩) (⟨0, 26, 0⟩) (@Cash.Proof.preL ℝ _ q4 q108 q72 q116 64 q266) (@Eq.refl Bool true)
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q4 _ _ _ 64 1 q266) rfl
   have q269 := Cash.Proof.preR (Shape.vol K) _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q108)
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q4 q108 q100 q128 64 1 q269) (@Eq.refl Bool true)
   have q271 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q197) (Cash.Proof.leaf ⟨1, 0, 0⟩ q205)
   have q272 := Cash.Proof.mulR _ _ _ _ _ _ q267 (Cash.Proof.mulR _ _ _ _ _ _ q268 q270 q271) (@Cash.Proof.ajs ℝ _ _ _)
   have q273 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q256 q263 q265) q272 (@Cash.Proof.both ℝ _ q264 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q264 _ _ (@Cash.Proof.aj ℝ _ q264 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.left0 ℝ _ q261 q262 _ _ _ (@Cash.Proof.ajs ℝ _ q261 _) (@Cash.Proof.aj ℝ _ _ q262)) (@Cash.Proof.aj ℝ _ _ _))
   have q274 := @Cash.Proof.cLeaf ℝ q7 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q275 := @Cash.Proof.left1 ℝ _ q204 q206 (Cash.Proof.leaf ⟨1, 0, 0⟩ q205) Cash.Proof.z q204 q274 (@Cash.Proof.azr ℝ q7 q204)
   have q276 := Cash.Proof.left0 _ _ _ _ _ q275 (@Cash.Proof.aj ℝ q7 q204 q210)
   let q277 := Cash.Proof.node q204 q210
   have q278 := Cash.Proof.right1 _ _ _ _ _ q276 (@Cash.Proof.aj ℝ q7 q264 q277)
   have q279 := @Cash.Proof.cLeaf ℝ q7 q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q280 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q197) q198 (Cash.Proof.leaf ⟨1, 0, 0⟩ q197) Cash.Proof.z q198 q279 (@Cash.Proof.azl ℝ q7 q198)
   have q281 := @Cash.Proof.aj ℝ q7 q198 (Cash.Proof.node q264 q277)
   have q282 := @Cash.Proof.cLeaf ℝ q7 q220 (⟨26, 0, 0⟩) (⟨0, 26, 0⟩) rfl
   have q283 := @Cash.Proof.left1 ℝ _ q219 q221 (Cash.Proof.leaf ⟨0, 26, 0⟩ q220) Cash.Proof.z q219 q282 (@Cash.Proof.azr ℝ q7 q219)
   have q284 := Cash.Proof.left1 _ _ _ _ _ q283 (@Cash.Proof.aj ℝ q7 q223 q219)
   let q285 := Cash.Proof.node q223 q219
   let q286 := Cash.Proof.node q233 q261
   have q287 := Cash.Proof.both _ _ _ _ _ _ _ q284 (@Cash.Proof.aj ℝ q7 q233 q261) (@Cash.Proof.aj ℝ q7 q285 q286)
   have q288 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q285 q286) q262
   have q289 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q280 q278 q281) (Cash.Proof.right0 _ _ _ _ _ q287 q288) (@Cash.Proof.aj ℝ _ _ _)
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) q85 rfl
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.preL ℝ _ q4 q114 q36 _ 64 (@Cash.Proof.preR ℝ _ q27 q114 _ q114 1 (@Cash.Proof.epsR ℝ q7 q114))) rfl
   have q293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q4 q9 q36 _ 65 q28) rfl
   let q294 := Cash.Proof.pre q27 1 q114
   let q295 := Cash.Proof.pre q4 64 q294
   let q296 := Cash.Proof.leaf ⟨26, 0, 0⟩ q295
   let q297 := Cash.Proof.pre q27 1 q9
   let q298 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q297)
   have q299 := Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@Cash.Proof.aj ℝ q7 q296 q298)
   let q300 := Cash.Proof.leaf ⟨26, 0, 0⟩ q88
   let q301 := Cash.Proof.node q296 q298
   have q302 := Cash.Proof.mulL _ _ _ _ _ _ q291 q299 (@Cash.Proof.aj ℝ q7 q300 q301)
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 65 q57) rfl
   let q304 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q60)
   have q305 := @Cash.Proof.aj ℝ q7 q304 (Cash.Proof.node q300 q301)
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q4 q64 q36 _ 65 q68) rfl
   have q307 := Cash.Proof.preR q27 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q114)
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 65 q307) rfl
   let q309 := Cash.Proof.pre q27 1 q64
   let q310 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 q309)
   let q311 := Cash.Proof.pre q4 65 q294
   let q312 := Cash.Proof.leaf ⟨0, 1, 0⟩ q311
   have q313 := Cash.Proof.mulL _ _ _ _ _ _ q306 q308 (@Cash.Proof.aj ℝ q7 q310 q312)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q85) rfl
   let q315 := Cash.Proof.node q310 q312
   let q316 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q317 := Cash.Proof.mulL _ _ _ _ _ _ q313 q314 (@Cash.Proof.aj ℝ q7 q315 q316)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 64 q57) rfl
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q4 q92 q36 _ 65 q96) rfl
   let q320 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 64 q60)
   let q321 := Cash.Proof.pre q4 65 (Cash.Proof.pre q27 1 q92)
   let q322 := Cash.Proof.leaf ⟨0, 1, 0⟩ q321
   have q323 := Cash.Proof.mulL _ _ _ _ _ _ q318 q319 (@Cash.Proof.ajs ℝ q7 q320 q322)
   let q324 := Cash.Proof.node q322 q320
   let q325 := Cash.Proof.node q315 q316
   have q326 := Cash.Proof.mulL _ _ _ _ _ _ q323 q317 (@Cash.Proof.ajs ℝ q7 q324 q325)
   have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q4 q100 q36 _ 1 q104) rfl
   let q328 := Cash.Proof.pre q4 1 (Cash.Proof.pre q27 1 q100)
   let q329 := Cash.Proof.leaf ⟨0, 1, 0⟩ q328
   have q330 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.node q325 q324) q329
   have q331 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q303 q302 q305) (Cash.Proof.mulL _ _ _ _ _ _ q326 q327 q330) (@Cash.Proof.ajs ℝ _ _ _)
   have q333 := @Cash.Proof.preR ℝ _ q4 q294 Cash.Proof.eps q294 64 (@Cash.Proof.epsR ℝ q7 q294)
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 26, 0⟩) (⟨0, 26, 0⟩) q333 (@Eq.refl Bool true)
   have q335 := Cash.Proof.preR q4 _ _ _ 65 (@Cash.Proof.epsR ℝ q7 q294)
   have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q335 rfl
   let q337 := Cash.Proof.leaf ⟨0, 26, 0⟩ q295
   let q338 := Cash.Proof.leaf ⟨1, 0, 0⟩ q311
   have q339 := Cash.Proof.mulR _ _ _ _ _ _ q334 q336 (@Cash.Proof.ajs ℝ q7 q337 q338)
   let q340 := Cash.Proof.pre q4 64 Cash.Proof.eps
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 26, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q340) rfl
   have q342 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 65 Cash.Proof.eps)
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q342 rfl
   have q344 := Cash.Proof.mulR _ _ _ _ _ _ q341 q343 (@Cash.Proof.aj ℝ _ _ _)
   let q345 := Cash.Proof.leaf ⟨26, 0, 0⟩ q340
   let q346 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 65 Cash.Proof.eps)
   have q347 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q345 q338) (Cash.Proof.node q337 q346)
   have q348 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q345 q338) (@Cash.Proof.ajs ℝ q7 q346 q337) q347
   have q349 := Cash.Proof.preL q27 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q114)
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q349 rfl
   have q351 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q294) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q352 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q27) (@Cash.Proof.normAtom ℝ q7 (q27⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q350 q351
   have q353 := Cash.Proof.heqMul _ _ _ q352 (Cash.Proof.mulL _ _ _ _ _ _ q344 q339 q348)
   have q354 := @Cash.Proof.cLeaf ℝ q7 q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q355 := @Cash.Proof.left1 ℝ _ q310 q312 q338 Cash.Proof.z q310 q354 (@Cash.Proof.azr ℝ q7 q310)
   let q356 := Cash.Proof.node q310 q316
   have q357 := @Cash.Proof.left0 ℝ _ q315 q316 q338 q310 q356 q355 (@Cash.Proof.aj ℝ q7 q310 q316)
   have q358 := Cash.Proof.left0 _ _ _ _ _ q357 (@Cash.Proof.aj ℝ q7 q356 q324)
   let q359 := Cash.Proof.node q356 q324
   have q360 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q345 q329) q359
   have q361 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q329 q345) q358 q360
   have q362 := @Cash.Proof.cLeaf ℝ q7 q295 (⟨26, 0, 0⟩) (⟨0, 26, 0⟩) rfl
   have q363 := @Cash.Proof.left0 ℝ _ q296 q298 q337 Cash.Proof.z q298 q362 (@Cash.Proof.azl ℝ q7 q298)
   let q364 := Cash.Proof.node q300 q298
   have q365 := @Cash.Proof.left1 ℝ _ q300 q301 q337 q298 q364 q363 (@Cash.Proof.aj ℝ q7 q300 q298)
   have q366 := Cash.Proof.right0 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q7 q364 q346)
   let q367 := Cash.Proof.node q364 q346
   have q368 := Cash.Proof.left1 _ _ _ _ _ q366 (@Cash.Proof.aj ℝ q7 q304 q367)
   have q369 := Cash.Proof.both _ _ _ _ _ _ _ q361 q368 (@Cash.Proof.aj ℝ _ _ _)
   have q371 := @Cash.Proof.cLeaf ℝ q7 q328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q372 := @Cash.Proof.right1 ℝ _ q345 q329 (Cash.Proof.leaf ⟨1, 0, 0⟩ q328) Cash.Proof.z q345 q371 (@Cash.Proof.azr ℝ q7 q345)
   have q373 := Cash.Proof.right0 _ _ _ _ _ q372 (@Cash.Proof.aj ℝ q7 q345 q359)
   let q374 := Cash.Proof.node q304 q367
   have q375 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q345 q359) q374
   have q377 := @Cash.Proof.cLeaf ℝ q7 q321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q378 := @Cash.Proof.right0 ℝ _ q322 q320 (Cash.Proof.leaf ⟨1, 0, 0⟩ q321) Cash.Proof.z q320 q377 (@Cash.Proof.azl ℝ q7 q320)
   have q379 := Cash.Proof.right1 _ _ _ _ _ q378 (@Cash.Proof.aj ℝ q7 q356 q320)
   let q380 := Cash.Proof.node q356 q320
   have q381 := Cash.Proof.right1 _ _ _ _ _ q379 (@Cash.Proof.aj ℝ q7 q345 q380)
   have q382 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q345 q380) q374
   have q384 := @Cash.Proof.cLeaf ℝ q7 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q385 := @Cash.Proof.right1 ℝ _ q310 q316 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) Cash.Proof.z q310 q384 (@Cash.Proof.azr ℝ q7 q310)
   have q386 := Cash.Proof.right0 _ _ _ _ _ q385 (@Cash.Proof.aj ℝ q7 q310 q320)
   have q387 := @Cash.Proof.aj ℝ q7 q345 (Cash.Proof.node q310 q320)
   have q388 := @Cash.Proof.cLeaf ℝ q7 q88 (⟨0, 26, 0⟩) (⟨26, 0, 0⟩) rfl
   have q389 := @Cash.Proof.right0 ℝ _ q300 q298 (Cash.Proof.leaf ⟨0, 26, 0⟩ q88) Cash.Proof.z q298 q388 (@Cash.Proof.azl ℝ q7 q298)
   have q390 := Cash.Proof.right0 _ _ _ _ _ q389 (@Cash.Proof.aj ℝ q7 q298 q346)
   have q391 := @Cash.Proof.aj ℝ q7 q304 (Cash.Proof.node q298 q346)
   have q392 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q386 q387) (Cash.Proof.right1 _ _ _ _ _ q390 q391) (@Cash.Proof.aj ℝ _ _ _)
   have q394 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q340) rfl
   have q395 := @Cash.Proof.preB ℝ _ q4 Cash.Proof.eps q309 q309 64 1 (@Cash.Proof.epsL ℝ q7 q309)
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q395 (@Eq.refl Bool true)
   have q397 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q60 q60 64 (@Cash.Proof.epsL ℝ q7 q60)
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 (@Eq.refl Bool true)
   have q399 := Cash.Proof.mulR _ _ _ _ _ _ q396 q398 (@Cash.Proof.aj ℝ q7 q310 q320)
   have q400 := Cash.Proof.preB q4 _ _ _ 64 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q400 rfl
   have q402 := @Cash.Proof.preB ℝ _ q4 Cash.Proof.eps q297 q297 64 1 (@Cash.Proof.epsL ℝ q7 q297)
   have q403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q402 (@Eq.refl Bool true)
   have q404 := Cash.Proof.mulR _ _ _ _ _ _ q403 q401 (@Cash.Proof.aj ℝ q7 q298 q346)
   have q405 := Cash.Proof.preB q4 _ _ _ 64 1 (@Cash.Proof.epsL ℝ q7 q60)
   have q406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q405 rfl
   have q407 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q394 q399 q387) (Cash.Proof.mulR _ _ _ _ _ _ q406 q404 q391) (@Cash.Proof.aj ℝ _ _ _)
   have q409 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 q309) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q410 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q411 := Cash.Proof.right0 _ _ _ _ _ q409 (@Cash.Proof.azl ℝ q7 q410)
   have q412 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨26, 0, 0⟩ Cash.Proof.eps) q410
   let q413 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q414 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨26, 0, 0⟩ Cash.Proof.eps) q410) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q61) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 q297)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q413)))
   have q415 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q411 q412) q414
   have q419 := Grains.Proof.step _ _ _ q16 q17 0 1 _ 1 _ _ (Grains.Proof.nil q4) rfl
   have q420 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q413 q419 rfl
   have q421 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q413 q420 rfl
   have q422 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 1024 Cash.Proof.eps q413 q421 rfl
   let q423 := Cash.Proof.leaf ⟨1, 0, 0⟩ q413
   have q424 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q413 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q423)
     (Grains.Proof.b_one 1000000 rfl) q422 rfl (@Cash.Proof.aj ℝ _ _ _)
   have q425 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 26, 0⟩)
     (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q426 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q7 q413) rfl
   have q427 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 26, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q413)
   have q428 := Cash.Proof.hmul _ _ _ _ _ q424 q76 (Cash.Proof.mulL _ _ _ _ _ _ q425 q426 q427)
   have q429 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q430 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999987, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q429 rfl
   have q431 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 26, 0⟩ Cash.Proof.eps) q423
   have q432 := @Cash.Proof.aLeaf ℝ q7 q413 (⟨13, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999987, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q433 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q428 q430 (Cash.Proof.left1 _ _ _ _ _ q432 q431)
   have q435 := fun (q1 : ¬q3 ≤ q6) => have q192 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q191 (Cash.Proof.negLE _ _ _ q1) :); have q236 := (Cash.Proof.hmul _ _ _ _ _ q192 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q71 rfl) q235 :);
     have q290 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q236 (Cash.Proof.heqMul _ _ _ q255 q273) q289 :); have q332 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q290 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q331 :);
     have q370 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q332 q353 q369 :); have q376 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q106 q370 (Cash.Proof.right0 _ _ _ _ _ q373 q375) :);
     have q383 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q99 q376 (Cash.Proof.right0 _ _ _ _ _ q381 q382) :); have q393 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q91 q383 q392 :);
     have q408 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q71 rfl) q393 q407 :); have q416 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q70 q408 q415 :);
     have q417 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q63 q416 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q410 _ _ _ (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q61 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q418 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q417
     (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q434 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q418 q433 (@Cash.Proof.both ℝ _ _ _ _ q423 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q413 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q434 :)
   exact Classical.byContradiction q435)

lemma execution (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has ((a.slots.prod (k.prod i).slots).prod b.slots)) :
    ∃ V W : D.Stage, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet A.stamp := by
  have d := h.deal g
  let V := A.cut.post T
  have mint : S.wallet.Mint V.wallet A.port true 1 := d.mint _ _ _ (by decide) rfl rfl (by
    change 1 ≤ stock {A.head.ticket} _
    rw [stock_sum, Finset.sum_singleton, if_pos (by rfl)])
  have use : V.wallet.Has ((A.compare k i).prod (b.proj 0 1)).slots := by
    rw [Block.slots_prod,compare_slots]
    exact d.receipt.with_mint_extra mint has
  obtain ⟨W,s,r,u⟩ := d.state.peel h.R _ _ use
  rw [compare_slots] at r

  refine ⟨V,W,d.state,s,d.receipt.toMove,mint,rfl,le_rfl,h.spent g,
    d.receipt.then_mint mint r, ?_⟩
  change (A.cut.post T).wallet.cold (A.compare k i) ≤
    _ - W.wallet.cold (b.proj 0 1) + _
  have rhs := h.estimate (b := b) (k := k) (i := i) g
    (has.of_bag (by simp [SlotList.bag_prod,add_assoc]))
  linarith only [u,rhs,overhead a b k i]

end Arm.Loaded

lemma Stage.State.execute (R : D.Ready) (g : S.State)
    (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I)
    (size : (K.prod I).vol ≤ P.s.H / 4)
    (has : S.wallet.Has ((a.prod (k.prod i)).slots.prod b.slots)) :
    ∃ V W : D.Stage, ∃ s, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet s := by
  rw [Bundle.slots_prod] at has
  obtain ⟨T,x,d⟩ := g.draft R has.left.left
  obtain ⟨A,h,rfl⟩ := Arm.Loaded.load (a := a) R d.sound x d.sub size
  obtain ⟨V,W,q⟩ := h.execution d has
  exact ⟨V,W,_,q⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
