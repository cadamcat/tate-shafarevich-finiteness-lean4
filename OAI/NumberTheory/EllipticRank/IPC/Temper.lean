-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Tile
public import OAI.NumberTheory.EllipticRank.IPC.DPI
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma kernel_score (A : D.Press a false n) : A.score = A.b := rfl

variable {A : D.Press a img n} {T : D.Stage}

lemma other_tile {i j} (ne : j ≠ i) :
    A.tile j ≤ A.x.batch (blueprint a img) (Finset.univ.erase i) :=
  (A.read j).trans (A.x.in_batch (blueprint a img) (i := j) (by simp [ne]))

lemma moving {X : Exact E.Ω} {i : Fin n} {d : ℝ}
    (b : T.base A.x.box ≤ X) (thisTile : A.tile i d ≤ X)
    (others : ∀ j, j ≠ i → A.tile j ≤ X) :
    A.cut.freeze + (A.post T).slide (A.ticket i) d ≤ X := by
  refine Test.both ?_ (Test.both (Test.both ((T.y_base _).trans b) ?_) (Test.snd_le.trans thisTile))
  · change (∑ j, A.freeze j) ≤ X
    refine Test.sum_le.mpr (fun j _ => ?_)
    by_cases n : j = i
    · subst j; exact Test.fst_le.trans thisTile
    exact Test.fst_le.trans (others j n)
  refine Test.sum_le.mpr fun x m => ?_
  obtain ⟨m,r⟩ := Finset.mem_sdiff.mp m
  rcases Finset.mem_union.mp m with m|m
  · exact (in_tray m _).trans (Test.snd_le.trans b)
  obtain ⟨j,rfl⟩ := A.mem_iff.mp m
  exact Test.snd_le.trans (others j (by rintro rfl; simp at r))

namespace Fit

lemma proj (h : A.Fit T) (i) : T.τ.H T.foot (right (A.src i)) = A.b :=
  (h.model.proj a (A.x.nth i) (h.ith i)).symm

lemma image_score {B : D.Press a true n} (h : B.Fit T) (i : Fin n) :
    B.b ≤ B.score + (wr a + we a) := by
  rw [← h.proj i, score, h.model.cold _ _ (h.ith i)]
  refine ((B.x.nth i).light_lower a h.g (h.ith i)).trans (add_le_add ?_ le_rfl)
  refine ((h.g.toSafe.block_good _ (h.ith i)).bid.down ?_).cold
    ((B.x.nth i).light_good a h.g.toSafe (h.ith i) _ _)
  rw [Stage.block,add_assoc]
  exact add_le_add le_rfl (B.read i)

lemma pulse (h : A.Fit T) (i) {d} (n : |d| ≤ 1) :
    T.τ.Bid none (T.base (A.x.nth i).box + A.tile i d)
      (A.score + d * A.stamp.rate + 2 * we a) := by
  have r : |if img then (-1 : ℝ) else d| ≤ 1 := by split; norm_num; exact n
  have q : (if img then -1 else d) ≤ (if img then d else 1) := by
    split
    · exact (abs_le.mp n).1
    · exact (abs_le.mp n).2
  refine ((((A.x.nth i).light_good a h.g.toSafe (h.ith i) _ _).bid.mono
    ((A.x.nth i).light a h.g (h.ith i) r q)).down
      (by rw [add_assoc]; exact add_le_add le_rfl (A.tile_le i d))).mono ?_
  erw [h.proj i]
  cases img
  · rw [kernel_score]
    simp [stamp]
    linarith only [we_nn a]
  · simp [stamp]
    linarith only [h.image_score i]

lemma linear (h : A.Fit T) (i) : (A.post T).Linear (A.ticket i) := by
  intro d n
  have g := h.safe.slide (A.cut.mint T (A.mem i)) d
  have b := A.x.bid_erase (blueprint a img) h.model h.sub i (h.pulse i n) (A.tile_stamp i d)
  have b := b.mono (add_le_add (h.rest_price i) le_rfl)
  rw [A.step T] at g ⊢
  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one]
    exact moving Test.fst_le (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _
                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tile A i d)
                                  have q2 := Test.subright (Draw.batch (blueprint a img) A.x (Finset.erase Finset.univ i)) q1
                                  exact Test.subright (Stage.base T (Draw.box A.x)) q2))
      (fun _ n => (other_tile n).trans (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _ _ _
                                            have q1 := @le_refl (Test Clock.dry (Ω E)) Test.instPreorder (Draw.batch (blueprint a img) A.x (Finset.erase Finset.univ i))
                                            exact Test.subright (Stage.base T (Draw.box A.x)) (Test.subleft (tile A i d) q1))))
  rw [h.charge]
  change _ ≤ d * A.stamp.rate + A.stamp.err
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q5 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (we a)) q4 q6
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@we_nn P (Shape.prod K I) a)
   have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14))
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
   have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
   let q22 := Scale.H P.s
   have q23 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q23 rfl
   have q25 := Cash.Proof.hmul _ _ _ _ _ q8 (Grains.Proof.pos (⟨3, 0, 0⟩) _ q21 rfl) q24
   let q26 := Cash.Proof.pre (score A) 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (score A)) q27
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (full A) 1 Cash.Proof.eps)
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (full A)) q28 (@Cash.Proof.ajs ℝ q3 q29 q30)
   let q32 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q33 q30) q29
   have q35 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q30 q33) q34
   have q36 := Cash.Proof.normAdd _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ q3 (loss A)) q35
   let q37 := Cash.Proof.pre (stamp A).rate 1 Cash.Proof.eps
   have q38 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q37)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) (@Cash.Proof.normAtom ℝ q3 ((stamp A).rate)) q39
   have q41 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (score A)) q40 (@Cash.Proof.aj ℝ _ _ _)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (we a)) q42
   have q44 := Cash.Proof.normAdd _ _ _ _ _ q41 q43 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q45 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q46 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
   have q47 := Cash.Proof.right1 _ _ _ _ _ q45 (@Cash.Proof.azr ℝ q3 q46)
   have q48 := Cash.Proof.left1 _ _ _ _ _ q47 (@Cash.Proof.aj ℝ q3 q33 q46)
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 q37)
   have q50 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q33 q46) (Cash.Proof.node q49 q29)
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q48 (@Cash.Proof.ajs ℝ q3 q29 q49) q50
   have q52 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (full A) 1 Cash.Proof.eps)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normAtom ℝ q3 (full A)) q53
   have q55 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (full A) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q36 q44 q51) (Cash.Proof.normNeg _ _ _ q54 q55) (@Cash.Proof.left1 ℝ _ _ _ _ q49 _ (@Cash.Proof.left1 ℝ _ q49 q29 _ _ q49 q55 (@Cash.Proof.azr ℝ _ q49))
     (@Cash.Proof.aj ℝ _ _ q49))
   have q57 := Cash.Proof.normAdd _ _ _ _ _ q40 (@Cash.Proof.normAtom ℝ q3 ((stamp A).err)) (@Cash.Proof.ajs ℝ _ q49 _)
   let q58 := Cash.Proof.pre (stamp A).err 1 Cash.Proof.eps
   have q59 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 q37) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q63 := Cash.Proof.node q46 q62
   have q64 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q46 q62) (@Cash.Proof.aj ℝ q3 q33 q63)
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q64 q60 (@Cash.Proof.azr ℝ q3 (Cash.Proof.node q33 q63))
   have q66 := Cash.Proof.normSub _ _ _ _ _ q56 (Cash.Proof.normNeg _ _ _ q57 q61) q65
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
   have q69 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q58)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
   let q71 := Cash.Proof.pre q22 1 q5
   let q72 := Cash.Proof.leaf ⟨2, 0, 0⟩ q71
   let q73 := Cash.Proof.pre q22 1 q58
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ q3 q72 q74)
   have q76 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q32)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   let q78 := Cash.Proof.pre q22 1 q32
   have q79 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.node q72 q74)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 5) (@Cash.Proof.normAtom ℝ q3 (we a)) q81
   have q83 := @Cash.Proof.aj ℝ q3 q33 (Cash.Proof.leaf ⟨5, 0, 0⟩ q5)
   have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (loss A)) q82 q83
   let q85 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
   have q86 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q33 (Cash.Proof.leaf ⟨5, 0, 0⟩ q5)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q85)
   have q87 := Cash.Proof.normAdd _ _ _ _ _ q84 (@Cash.Proof.normAtom ℝ q3 (q22⁻¹)) q86
   have q88 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q91 := @Cash.Proof.cLeaf ℝ q3 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((stamp A).err)) (Cash.Proof.normNeg _ _ _ q87 q92) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 (@fines E P D K I a img qi1 A)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q23 rfl
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   let q98 := Cash.Proof.leaf ⟨0, 5, 0⟩ q71
   let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
   have q100 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj ℝ q3 q98 q99)
   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   let q102 := Cash.Proof.node q98 q99
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q95 q100 (@Cash.Proof.aj ℝ q3 q101 q102)
   have q104 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q85)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   let q106 := Cash.Proof.pre q22 1 q85
   have q107 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node q101 q102) (Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
   have q108 := Cash.Proof.hmul _ _ _ _ _ q94 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q103 q105 q107)
   have q109 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q85)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   have q112 := @Cash.Proof.ajs ℝ q3 q111 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q113 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q22) (@Cash.Proof.normAtom ℝ q3 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q110 q112
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q106) (@Eq.refl Bool true)
   have q116 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q111
   have q117 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q111 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q111 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q111) q114 q115 q116
   have q118 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q108 (Cash.Proof.heqMul _ _ _ q113 q117) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q111 _ _ _ (@Cash.Proof.cLeaf ℝ _ q106 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q119 := @Cash.Proof.cLeaf ℝ q3 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := @Cash.Proof.aLeaf ℝ q3 q71 (⟨2, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 3, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q122 := Cash.Proof.leaf ⟨0, 3, 0⟩ q71
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azr ℝ q3 q122)
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q119 q123 (@Cash.Proof.azl ℝ q3 q122)
   have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q122
   have q128 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q129 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := fun (q1 : ¬full A - score A + loss A + (score A + d * (stamp A).rate + 2 * we a) - 1 * full A ≤ d * (stamp A).rate + (stamp A).err) => have q67 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66
     (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q80 := (Cash.Proof.hmul _ _ _ _ _ q67 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q77 q75 q79) :);
     have q126 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q80 q118 (Cash.Proof.right1 _ _ _ _ _ q124 q125) :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q126
     (@Cash.Proof.right1 ℝ _ _ q122 _ _ _ (@Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q130 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q127 q128 q129 :); (Cash.Proof.hfalse q130 :)
   exact Classical.byContradiction q131)

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
