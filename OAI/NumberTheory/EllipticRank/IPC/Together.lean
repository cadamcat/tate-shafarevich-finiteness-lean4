-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Flash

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

lemma Cut.Feasible.pass {T : D.Stage} {C : D.Cut} (h : C.Feasible T) (g : T.Safe)
    {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x)
    (r : (C.post T).τ.Live (C.post T).foot x) :
    (C.post T).τ.H (C.post T).foot x ≤ T.τ.H T.foot x := by
  rw [H,H,Stage.foot_stamp,Stage.foot_stamp]
  refine h.through g (g.good.tap l 1) ((h.safe g).good.tap r 1)
    (((tray_mono h.take _).trans Test.snd_le).trans Test.fst_le) ?_
  rw [h.foot,add_right_comm T.foot]
  exact add_le_add (add_le_add (T.base_le _) le_rfl) le_rfl

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma Fit.pub {A : D.Press a false n} {T : D.Stage} (h : A.Fit T) (i) :
    (A.post T).τ.Live 0 (right (A.src i)) := by
  rw [A.step]
  have k : A.freeze i ≤ A.cut.freeze := by
    change _ ≤ ∑ i, A.freeze i
    apply Test.le_sum (Finset.mem_univ i)
  exact h.ready.publish k zero_lt_one

lemma public_add {F : Type} [AddCommGroup F] {x y : E.Ω → F}
    {τ : E.Trace} {G : Exact E.Ω}
    (g : τ.Good G) (l : τ.Live G x) (p : τ.Live 0 y) :
    τ.H G (x+y) ≤ τ.H G x := by
  have b := (g.H_bid l).free (Live.at_depth p 1) (by simp)
  refine (b.down ?_).boundH g (Live.map₂ l (p.up Test.nonneg) (· + ·))
  exact Test.both (by (set_option backward.isDefEq.respectTransparency false in
                       have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.stamp G 0)
                       exact Test.subleft (tap y 1) (Test.subleft (tap x 1) q1))) (Test.tap_add (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap x 1)
                                                                                                     exact Test.subleft (tap y 1) (Test.subright (Test.stamp G 0) q1))) (by 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap y 1)
                                                                                    exact Test.subright (Test.stamp G 0 + tap x 1) q1)))

open Stage

structure Together (A : D.Press a img n) (V T : D.Stage) (y : D.Draw a.slots) : Prop where
  fit : A.Fit T
  post : V.Model (A.post T)
  rem : y.box ⊆ A.cut.keep T

namespace Together

variable {V T : D.Stage} {y : D.Draw a.slots}
section
variable {A : D.Press a img n} (h : A.Together V T y)
include h

lemma pre : y.box ⊆ T.box := h.rem.trans (A.cut.sub T)
lemma sub : y.box ⊆ (A.post T).box := h.rem.trans (A.cut.save T)
lemma dis (i) : Disjoint (A.x.nth i).box y.box :=
  (A.cut.take_dis T).symm.mono (A.x.nth_sub _) h.rem
lemma apart (i) : Disjoint (A.solo i).box y.box :=
  h.fit.feasible.give_dis.symm.mono (A.solo_sub _) h.rem

lemma two : ∃ i j : Fin n, i ≠ j := by
  have := h.fit.hn
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

end

set_option maxHeartbeats 4000000 in
lemma kernel {A : D.Press a false n} (h : A.Together V T y) :
    V.wallet.q.minusK a A.one ≤ wr a + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusK a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm]
  erw [A.solo_beam i]
  have e (x : E.Ω → (K.prod I).Label) : x - zip (α := K) (A.out i) (0 : E.Ω → I.Label) =
      (x - A.src i) + zip (0 : E.Ω → K.Label) (right (A.src i)) := by
    ext <;> simp [out,part,zip,left,right]
  rw [e]
  have s := h.fit.pub i
  have l : (A.post T).τ.Live (A.post T).foot (y.beam a - A.src i) :=
    Live.map₂ (y.live_beam a h.sub) (live_zip (α := K) (A.live_out T i) (s.up Test.nonneg)) (· - ·)
  refine (public_add (y := zip (0 : E.Ω → K.Label) (right (A.src i))) h.fit.safe.good l
    (live_zip (.le tap_zero) s)).trans
    ((h.fit.feasible.pass (x := y.beam a - A.src i) h.fit.g.toSafe
      (Live.map₂ (y.live_beam a h.pre) (live_src h.fit i) (· - ·)) l).trans ?_)
  refine (h.fit.g.bundle_diag a h.fit.nh h.fit.R h.fit.size y (A.x.nth i) (A.x.nth j) h.pre (h.fit.ith i)
    (h.fit.ith j) (h.dis j).symm (A.x.nth_dis n)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
   let q4 := Shape.vol (Shape.prod K I)
   let q5 := wr a + 3 * we a + 7 * Scale.fee P.s q4
   let q6 : ℝ := Nat.cast P.s.G
   let q7 := wr a + (stamp A).err + q6 * Scale.fee P.s q4
   have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   let q14 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q15 := @Cash.Proof.certify _ q14 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Shape.vol_nonneg P.g (Shape.prod K I))
   have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16)
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16))
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   let q22 := Scale.H P.s
   have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21) 1 1 _ 0 _ _ (Grains.Proof.nil q22) rfl
   let q24 := Cash.Proof.pre q22 1 Cash.Proof.eps
   have q25 := Grains.Proof.step _ _ _ q19 q20 0 0 _ 0 q24 q24 q23 rfl
   have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16))) 0 0 _ 0 q24 q24 q25 rfl
   have q27 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)) 0 0 _ 0 q24 q24 q26 rfl
   have q28 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 0 q24 q24 q27 rfl
   have q29 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 q24 q24 q28 rfl
   let q30 := Cash.Proof.pre q6 1 q24
   have q31 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q24 q30 q29 rfl
   have q32 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q24 q30 q31 rfl
   have q33 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 q24 q30 q32 rfl
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q35 := Grains.Proof.repay 1000000 1024 13 q24 q30 (Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q33 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q36 := @Cash.Proof.hpos ℝ q14 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q30) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 7, 0⟩)
     (@Cash.Proof.epsR ℝ q14 q24) rfl
   have q39 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30) (Cash.Proof.leaf ⟨0, 7, 0⟩ q24)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q35 q36 (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39)
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
   have q42 := Grains.Proof.pre_pos _ 1 _ q41 Grains.Proof.eps_pos
   have q43 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) q42
   have q44 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
   have q45 := @Cash.Proof.aLeaf ℝ q14 q30 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.aj ℝ q14 q34 (Cash.Proof.leaf ⟨0, 7, 0⟩ q24)
   have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q40 q44 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
   let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q49 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q48)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q49) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q49 rfl
   let q52 := Cash.Proof.pre q22 1 q48
   let q53 := Cash.Proof.pre q6 1 q52
   have q54 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.leaf ⟨0, 7, 0⟩ q52)
   have q55 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q15 q47 (Cash.Proof.mulR _ _ _ _ _ _ q50 q51 q54)
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q57 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q58 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (we a)) q56 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (@we_nn P (Shape.prod K I) a)
   have q61 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q57)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 64 q61) (@Eq.refl Bool true)
   have q63 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) q42
   have q64 := Cash.Proof.hmul _ _ _ _ _ q60 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q63 rfl) q62
   let q65 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (loss A)) q56 q66
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (@loss_nn E P D K I a false qi1 A)
   have q69 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q65)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   have q71 := Cash.Proof.hmul _ _ _ _ _ q68 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q70
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q57) rfl
   have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q14 5) (@Cash.Proof.normAtom ℝ q14 (we a)) q72
   have q74 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨5, 0, 0⟩ q57)
   have q75 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (loss A)) q73 q74
   have q76 := Cash.Proof.normAdd _ _ _ _ _ q75 (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q77 := @Cash.Proof.cLeaf ℝ q14 q57 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf ℝ q14 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q79 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
   have q80 := @Cash.Proof.cLeaf ℝ q14 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q78 q80 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q77 q81 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 ((stamp A).err)) (Cash.Proof.normNeg _ _ _ q76 q82) (@Cash.Proof.ajs ℝ _ _ _)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 (@fines E P D K I a false qi1 A)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
   have q86 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q79)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q65)
   let q89 := Cash.Proof.pre q22 1 q79
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q85 q87 (@Cash.Proof.aj ℝ q14 q88 q90)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q61 rfl
   let q93 := Cash.Proof.pre q22 1 q57
   let q94 := Cash.Proof.leaf ⟨0, 5, 0⟩ q93
   let q95 := Cash.Proof.node q88 q90
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q91 (@Cash.Proof.aj ℝ q14 q94 q95)
   let q97 := Cash.Proof.pre (stamp A).err 1 Cash.Proof.eps
   have q98 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   let q100 := Cash.Proof.pre q22 1 q97
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   have q102 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q94 q95) q101
   have q103 := Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q96 q99 q102)
   have q104 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q79)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q107 := @Cash.Proof.ajs ℝ q14 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q108 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q22) (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q105 q107
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q89) (@Eq.refl Bool true)
   have q111 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106
   have q112 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q106) q109 q110 q111
   have q113 := @Cash.Proof.ajs ℝ q14 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q114 := @Cash.Proof.cLeaf ℝ q14 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.left1 ℝ _ q88 q90 q106 Cash.Proof.z q88 q114 (@Cash.Proof.azr ℝ q14 q88)
   let q116 := Cash.Proof.node q94 q88
   have q117 := @Cash.Proof.left1 ℝ _ q94 q95 q106 q88 q116 q115 (@Cash.Proof.aj ℝ q14 q94 q88)
   have q118 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q101) q116
   have q119 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q103 (Cash.Proof.heqMul _ _ _ q108 q112) (Cash.Proof.both _ _ _ _ _ _ _ q113 q117 q118)
   have q120 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q71 q119 (@Cash.Proof.right1 ℝ _ _ q116 _ q94 _ (@Cash.Proof.right1 ℝ _ q94 q88 _ _ q94 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ q94)) (@Cash.Proof.aj ℝ _ _ q94))
   let q121 := Cash.Proof.pre q6 64 q24
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q121) (@Eq.refl Bool true)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q6 q100 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q97 _ q97 1 1 (@Cash.Proof.epsR ℝ q14 q97))) rfl
   let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   let q125 := Cash.Proof.pre q6 64 (Cash.Proof.pre q22 2 q97)
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ q14 q124 q126)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.preR ℝ _ q6 q93 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q57 _ q57 1 1 (@Cash.Proof.epsR ℝ q14 q57))) rfl
   let q129 := Cash.Proof.pre q6 64 (Cash.Proof.pre q22 2 q57)
   have q130 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q124 q126) (Cash.Proof.leaf ⟨0, 5, 0⟩ q129)
   have q131 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q120 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q130)
   let q132 := q6 ^ 64
   let q133 := Cash.Proof.pre q132⁻¹ 1 Cash.Proof.eps
   have q134 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q133)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 (@Eq.refl Bool true)
   have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q4) (@Cash.Proof.normAtom ℝ q14 (q132⁻¹)) q135
   have q137 := Eq.trans (@Cash.Rules.div_rule ℝ q14 q4 q132) q136
   have q138 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) q137 (@Cash.Proof.aj ℝ _ _ _)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q79) rfl
   let q140 := Cash.Proof.pre q4 1 q133
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q140) (@Eq.refl Bool true)
   let q142 := Cash.Proof.leaf ⟨7, 0, 0⟩ q79
   let q143 := Cash.Proof.leaf ⟨7, 0, 0⟩ q140
   have q144 := Cash.Proof.mulR _ _ _ _ _ _ q139 q141 (@Cash.Proof.aj ℝ q14 q142 q143)
   let q145 := Scale.dust P.s + q4 / q132
   have q146 := Cash.Proof.normMul _ q145 _ _ _ (@Cash.Proof.normNat ℝ q14 7) q138 q144
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q57) rfl
   have q148 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q14 3) (@Cash.Proof.normAtom ℝ q14 (we a)) q147
   let q149 := Cash.Proof.pre (wr a) 1 Cash.Proof.eps
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   let q151 := Cash.Proof.leaf ⟨3, 0, 0⟩ q57
   have q152 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (wr a)) q148 (@Cash.Proof.ajs ℝ q14 q150 q151)
   let q153 := Cash.Proof.node q150 q142
   have q154 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q150 q142) (@Cash.Proof.aj ℝ q14 q151 q153)
   have q155 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q151 q153) q143
   have q156 := Cash.Proof.normAdd _ _ _ _ _ q152 q146 (Cash.Proof.right0 _ _ _ _ _ q154 q155)
   have q157 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q79)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
   have q159 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q140)
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
   let q161 := Cash.Proof.pre q6 1 q79
   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q161
   let q163 := Cash.Proof.pre q6 1 q140
   let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
   have q165 := Cash.Proof.mulR _ _ _ _ _ _ q158 q160 (@Cash.Proof.ajs ℝ q14 q162 q164)
   have q166 := Cash.Proof.normMul _ q145 _ _ _ (@Cash.Proof.normAtom ℝ q14 q6) q138 q165
   have q167 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q150 _ _ (@Cash.Proof.normAtom ℝ q14 (wr a)) (@Cash.Proof.normAtom ℝ q14 ((stamp A).err)) (@Cash.Proof.aj ℝ _ q150 _)) q166
     (@Cash.Proof.both ℝ _ q150 _ q164 q162 _ _ _ (@Cash.Proof.ajs ℝ _ q150 q164) (@Cash.Proof.aj ℝ _ _ q162) (@Cash.Proof.aj ℝ _ _ _))
   have q168 := @Cash.Proof.cLeaf ℝ q14 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf ℝ q14 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
   have q171 := @Cash.Proof.both ℝ _ q164 q150 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q149) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q172 := @Cash.Proof.cLeaf ℝ q14 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q173 := @Cash.Proof.cLeaf ℝ q14 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q174 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q161
   have q176 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q97) q162 q174 q175 Cash.Proof.z Cash.Proof.z Cash.Proof.z q172 q173 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q171 q176 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q178 := @Cash.Proof.left0 ℝ _ q150 q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ q149) Cash.Proof.z q142 q169 (@Cash.Proof.azl ℝ q14 q142)
   let q179 := Cash.Proof.node q151 q170
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q151 q170) q178 (@Cash.Proof.aj ℝ q14 q179 q142)
   let q181 := Cash.Proof.node q175 q143
   have q182 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q143 q175) (@Cash.Proof.aj ℝ q14 q174 q181)
   have q183 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q179 q142) (Cash.Proof.node q174 q181)
   have q184 := Cash.Proof.normSub q5 _ _ _ _ q156 (Cash.Proof.normNeg q7 _ _ q167 q177) (Cash.Proof.both _ _ _ _ _ _ _ q180 q182 q183)
   have q186 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q57)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q186 rfl
   have q188 := @Cash.Proof.preB ℝ _ q6 q140 Cash.Proof.eps q140 1 64 (@Cash.Proof.epsR ℝ q14 q140)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q188 (@Eq.refl Bool true)
   let q190 := Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre q6 64 q57)
   let q191 := Cash.Proof.pre q6 65 q140
   let q192 := Cash.Proof.leaf ⟨0, 1, 0⟩ q191
   have q193 := Cash.Proof.mulL _ _ _ _ _ _ q187 q189 (@Cash.Proof.aj ℝ q14 q190 q192)
   have q194 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q79)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q194 rfl
   let q196 := Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre q6 64 q79)
   have q197 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q190 q192) q196
   have q198 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q97)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 rfl
   have q200 := Cash.Proof.preB q6 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q14 q79)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   have q202 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q140)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q202 rfl
   let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 q79)
   let q205 := Cash.Proof.pre q6 64 q140
   let q206 := Cash.Proof.leaf ⟨7, 0, 0⟩ q205
   have q207 := Cash.Proof.mulL _ _ _ _ _ _ q201 q203 (@Cash.Proof.aj ℝ q14 q204 q206)
   let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 64 q97)
   let q209 := Cash.Proof.node q204 q206
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q199 q207 (@Cash.Proof.aj ℝ q14 q208 q209)
   have q211 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q193 q195 q197) q210 (@Cash.Proof.aj ℝ _ _ _)
   have q213 := Cash.Proof.preB q6 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
   have q217 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q6 _ (@Cash.Proof.normAtom ℝ q14 q6)) q216
   have q218 := Cash.Proof.preB q6 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
   have q220 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q217 q214) q219
   have q221 := Cash.Proof.preB q6 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
   have q223 := Cash.Proof.preB q6 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
   have q225 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q220 q222) q224
   have q226 := Cash.Proof.preB q6 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
   have q228 := Cash.Proof.preL q6 _ _ _ 64 (@Cash.Proof.epsL ℝ q14 q133)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
   have q230 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 64 q133)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q231 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q225 q227) (@Cash.Proof.normAtom ℝ q14 (q132⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q229 q230
   have q232 := @Cash.Proof.preR ℝ _ q4 q133 Cash.Proof.eps q133 1 (@Cash.Proof.epsR ℝ q14 q133)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q6 q133 q48 q140 64 1 q232) (@Eq.refl Bool true)
   let q234 := Cash.Proof.pre q6 1 q48
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q234) (@Eq.refl Bool true)
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q234
   let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
   have q238 := Cash.Proof.mulL _ _ _ _ _ _ q235 q233 (@Cash.Proof.ajs ℝ q14 q236 q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q48) rfl
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q232) rfl
   let q241 := Cash.Proof.leaf ⟨7, 0, 0⟩ q48
   let q242 := Cash.Proof.leaf ⟨0, 7, 0⟩ q205
   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q239 q240 (@Cash.Proof.ajs ℝ q14 q241 q242)
   have q244 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q237 q236) (Cash.Proof.node q242 q241)
   have q245 := Cash.Proof.heqMul _ _ _ q231 (Cash.Proof.mulR _ _ _ _ _ _ q238 q243 q244)
   have q246 := @Cash.Proof.cLeaf ℝ q14 q205 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q247 := @Cash.Proof.left1 ℝ _ q204 q206 q242 Cash.Proof.z q204 q246 (@Cash.Proof.azr ℝ q14 q204)
   let q248 := Cash.Proof.node q208 q204
   have q249 := @Cash.Proof.left1 ℝ _ q208 q209 q242 q204 q248 q247 (@Cash.Proof.aj ℝ q14 q208 q204)
   have q250 := Cash.Proof.right0 _ _ _ _ _ q249 (@Cash.Proof.aj ℝ q14 q248 q241)
   have q251 := @Cash.Proof.cLeaf ℝ q14 q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q252 := @Cash.Proof.left1 ℝ _ q190 q192 q237 Cash.Proof.z q190 q251 (@Cash.Proof.azr ℝ q14 q190)
   let q253 := Cash.Proof.node q196 q236
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q14 q196 q236) (@Cash.Proof.aj ℝ q14 q190 q253)
   have q255 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q190 q253) (Cash.Proof.node q248 q241)
   have q257 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q61) rfl
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q49) rfl
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q86) rfl
   let q260 := Cash.Proof.pre q6 64 q89
   let q261 := Cash.Proof.leaf ⟨7, 0, 0⟩ q260
   let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q263 := Cash.Proof.mulL _ _ _ _ _ _ q259 q258 (@Cash.Proof.aj ℝ q14 q261 q262)
   let q264 := Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre q6 64 q93)
   let q265 := Cash.Proof.node q261 q262
   have q266 := Cash.Proof.mulL _ _ _ _ _ _ q257 q263 (@Cash.Proof.aj ℝ q14 q264 q265)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q49 rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q98) rfl
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 65 q86) rfl
   let q270 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 64 q100)
   let q271 := Cash.Proof.pre q6 65 q89
   let q272 := Cash.Proof.leaf ⟨0, 1, 0⟩ q271
   have q273 := Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@Cash.Proof.ajs ℝ q14 q270 q272)
   let q274 := Cash.Proof.leaf ⟨7, 0, 0⟩ q52
   have q275 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q272 q270) q274
   have q276 := Cash.Proof.mulL _ _ _ _ _ _ q266 (Cash.Proof.mulL _ _ _ _ _ _ q273 q267 q275) (@Cash.Proof.ajs ℝ _ _ _)
   let q278 := Cash.Proof.pre q6 64 Cash.Proof.eps
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q278) rfl
   have q280 := @Cash.Proof.epsL ℝ q14 (Cash.Proof.pre q6 65 Cash.Proof.eps)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
   have q282 := Cash.Proof.mulR _ _ _ _ _ _ q279 q281 (@Cash.Proof.aj ℝ _ _ _)
   have q283 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q89)
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q283 rfl
   have q285 := Cash.Proof.preR q6 _ _ _ 65 (@Cash.Proof.epsR ℝ q14 q89)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
   let q287 := Cash.Proof.leaf ⟨0, 7, 0⟩ q260
   let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q271
   have q289 := Cash.Proof.mulR _ _ _ _ _ _ q284 q286 (@Cash.Proof.ajs ℝ q14 q287 q288)
   let q290 := Cash.Proof.leaf ⟨7, 0, 0⟩ q278
   let q291 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 Cash.Proof.eps)
   have q292 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q290 q288) (Cash.Proof.node q287 q291)
   have q293 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q290 q288) (@Cash.Proof.ajs ℝ q14 q291 q287) q292
   have q294 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q282 q289 q293)
   have q295 := @Cash.Proof.cLeaf ℝ q14 q260 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q296 := @Cash.Proof.left0 ℝ _ q261 q262 q287 Cash.Proof.z q262 q295 (@Cash.Proof.azl ℝ q14 q262)
   let q297 := Cash.Proof.node q262 q291
   have q298 := @Cash.Proof.right0 ℝ _ q287 q291 q265 q262 q297 q296 (@Cash.Proof.aj ℝ q14 q262 q291)
   have q299 := Cash.Proof.left1 _ _ _ _ _ q298 (@Cash.Proof.aj ℝ q14 q264 q297)
   have q300 := @Cash.Proof.cLeaf ℝ q14 q271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @Cash.Proof.left0 ℝ _ q272 q270 q288 Cash.Proof.z q270 q300 (@Cash.Proof.azl ℝ q14 q270)
   let q302 := Cash.Proof.node q290 q274
   have q303 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q274 q290) q301 (@Cash.Proof.aj ℝ q14 q302 q270)
   have q304 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q302 q270) (Cash.Proof.node q264 q297)
   have q306 := Cash.Proof.preL q6 _ _ _ 64 (@Cash.Proof.epsL ℝ q14 q24)
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q306 rfl
   have q308 := Cash.Proof.preB q22 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q14 q48)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q308 rfl
   let q310 := Cash.Proof.leaf ⟨7, 0, 0⟩ q121
   let q311 := Cash.Proof.pre q22 2 q48
   let q312 := Cash.Proof.leaf ⟨7, 0, 0⟩ q311
   have q313 := Cash.Proof.mulL _ _ _ _ _ _ q307 q309 (@Cash.Proof.ajs ℝ q14 q310 q312)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q6 q100 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q97 _ q97 1 1 (@Cash.Proof.epsR ℝ q14 q97))) rfl
   have q315 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q312 q310) (Cash.Proof.leaf ⟨0, 1, 0⟩ q125)
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.preL ℝ _ q6 q93 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q57 _ q57 1 1 (@Cash.Proof.epsR ℝ q14 q57))) rfl
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q308) rfl
   have q318 := Cash.Proof.preL q6 _ _ _ 65 (@Cash.Proof.epsL ℝ q14 q24)
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q318 rfl
   let q320 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 q311)
   let q321 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 q24)
   have q322 := Cash.Proof.mulL _ _ _ _ _ _ q317 q319 (@Cash.Proof.aj ℝ q14 q320 q321)
   let q323 := Cash.Proof.node q320 q321
   have q324 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨3, 0, 0⟩ q129) q323
   have q325 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q313 q314 q315) (Cash.Proof.mulL _ _ _ _ _ _ q316 q322 q324) (@Cash.Proof.ajs ℝ _ _ _)
   have q327 := @Cash.Proof.aLeaf ℝ q14 q129 (⟨0, 5, 0⟩) (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q328 := Cash.Proof.leaf ⟨0, 2, 0⟩ q129
   have q329 := Cash.Proof.right1 _ _ _ _ _ q327 (@Cash.Proof.aj ℝ q14 q323 q328)
   have q330 := @Cash.Proof.cLeaf ℝ q14 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q331 := @Cash.Proof.aLeaf ℝ q14 q121 (⟨0, 1, 0⟩) (⟨7, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   let q332 := Cash.Proof.leaf ⟨6, 0, 0⟩ q121
   have q333 := Cash.Proof.right1 _ _ _ _ _ q331 (@Cash.Proof.aj ℝ q14 q312 q332)
   let q334 := Cash.Proof.node q312 q332
   have q335 := Cash.Proof.both _ _ _ _ _ _ _ q333 q330 (@Cash.Proof.azr ℝ q14 q334)
   let q336 := Cash.Proof.node q323 q328
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ q329 q335 (@Cash.Proof.aj ℝ q14 q336 q334)
   have q339 := Cash.Proof.preB q22 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 q48)
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q339) rfl
   have q341 := Cash.Proof.preR q6 _ _ _ 65 (@Cash.Proof.epsR ℝ q14 q24)
   have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q341 rfl
   have q343 := Cash.Proof.mulR _ _ _ _ _ _ q340 q342 (@Cash.Proof.aj ℝ q14 q320 q321)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.preR ℝ _ q6 q24 q93 _ 64 (@Cash.Proof.preB ℝ _ q22 _ q57 q57 1 1 (@Cash.Proof.epsL ℝ q14 q57))) rfl
   have q345 := Cash.Proof.mulR _ _ _ _ _ _ q344 q343 (@Cash.Proof.ajs ℝ q14 q328 q323)
   have q346 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q24)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q346 rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) q339 rfl
   have q349 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨6, 0, 0⟩ q278) q274 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) q332 q312 q334 q347 q348 (@Cash.Proof.ajs ℝ q14 q332 q312)
   have q350 := Cash.Proof.mulR _ _ _ _ _ _ q349 q345 (@Cash.Proof.ajs ℝ q14 q334 q336)
   have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q278) rfl
   have q355 := Cash.Proof.preB q6 _ _ _ 64 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q355 rfl
   have q357 := Cash.Proof.mulR _ _ _ _ _ _ q354 q356 (@Cash.Proof.aj ℝ _ _ q291)
   have q359 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 _ _ (Grains.Proof.nil q6) rfl
   let q360 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q361 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q360 q359 rfl
   have q362 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q360 q361 rfl
   have q363 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 Cash.Proof.eps q360 q362 rfl
   let q364 := Cash.Proof.leaf ⟨1, 0, 0⟩ q360
   have q365 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q360 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q364)
     (Grains.Proof.b_one 1000000 rfl) q363 rfl (@Cash.Proof.aj ℝ _ _ _)
   have q366 := @Cash.Proof.hpos ℝ q14 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 6, 0⟩)
     (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q360) rfl
   have q369 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q360)
   have q370 := Cash.Proof.hmul _ _ _ _ _ q365 q366 (Cash.Proof.mulL _ _ _ _ _ _ q367 q368 q369)
   have q371 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   have q372 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q371 rfl
   have q373 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q364
   have q374 := @Cash.Proof.aLeaf ℝ q14 q360 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q375 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q370 q372 (Cash.Proof.left1 _ _ _ _ _ q374 q373)
   have q377 := fun (q1 : ¬q5 ≤ q7) => have q185 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q184 (Cash.Proof.negLE _ _ _ q1) :); have q212 := (Cash.Proof.hmul _ _ _ _ _ q185 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q211 :);
     have q256 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q212 q245 (Cash.Proof.both _ _ _ _ _ _ _ q254 q250 q255) :); have q277 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q256 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q276 :);
     have q305 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q277 q294 (Cash.Proof.both _ _ _ _ _ _ _ q303 q299 q304) :); have q326 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q305 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q325 :);
     have q338 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q131 q326 q337 :); have q351 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q338 q350 :);
     have q352 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q64 q351 (@Cash.Proof.right1 ℝ _ _ _ _ q297 _ (@Cash.Proof.right0 ℝ _ _ q297 _ _ q297 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q297))
     (@Cash.Proof.aj ℝ _ _ q297)) :); have q353 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q55 q352 (@Cash.Proof.both ℝ _ _ _ _ q297 _ q291 _ (@Cash.Proof.right1 ℝ _ _ q274 _ _ _ (@Cash.Proof.cLeaf ℝ _ q52 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ q262 q291 _ _ q291 (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q291)) (@Cash.Proof.aj ℝ _ _ q291)) :);
     have q358 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q353 q357 :); have q376 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q358 q375 (@Cash.Proof.both ℝ _ _ _ _ q364 _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q360 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) :); (Cash.Proof.hfalse q376 :)
   exact Classical.byContradiction q377)

variable {A : D.Press a true n}

set_option maxHeartbeats 4000000 in
lemma image (h : A.Together V T y) :
    V.wallet.q.minusI A.one a ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusI A.one a (A.solo i) y
    ((A.solo_sub i).trans (A.cut.mint T)) h.sub (h.apart i)]
  erw [A.solo_beam i]
  refine (h.fit.feasible.pass h.fit.g.toSafe
    (Live.map₂ (live_right (live_src h.fit i)) (live_right (y.live_beam a h.pre)) (· - ·))
    (Live.map₂ (g := right (y.beam a)) (f := right (A.src i)) (A.live_out T i)
      (live_right (y.live_beam a h.sub)) (· - ·))).trans ?_
  refine (h.fit.g.shadow a h.fit.nh h.fit.R h.fit.size _ y _
    (h.fit.ith i) h.pre (h.fit.ith j) (A.x.nth_dis n) (h.dis j).symm (h.dis i)).trans ?_
  erw [h.fit.proj i]
  rw [show A.stamp.rate = A.b from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
   let q4 := Shape.vol (Shape.prod K I)
   let q5 := b A + 4 * we a + 7 * Scale.fee P.s q4
   let q6 : ℝ := Nat.cast P.s.G
   let q7 := b A + (stamp A).err + q6 * Scale.fee P.s q4
   have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   let q14 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q15 := @Cash.Proof.certify _ q14 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Shape.vol_nonneg P.g (Shape.prod K I))
   have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16)
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16))
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)))
   let q22 := Scale.H P.s
   have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21) 1 1 _ 0 _ _ (Grains.Proof.nil q22) rfl
   let q24 := Cash.Proof.pre q22 1 Cash.Proof.eps
   have q25 := Grains.Proof.step _ _ _ q19 q20 0 0 _ 0 q24 q24 q23 rfl
   have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16))) 0 0 _ 0 q24 q24 q25 rfl
   have q27 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q6 _ 64 _ q16)) 0 0 _ 0 q24 q24 q26 rfl
   have q28 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 0 q24 q24 q27 rfl
   have q29 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 q24 q24 q28 rfl
   let q30 := Cash.Proof.pre q6 1 q24
   have q31 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q24 q30 q29 rfl
   have q32 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q24 q30 q31 rfl
   have q33 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 q24 q30 q32 rfl
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q35 := Grains.Proof.repay 1000000 1024 13 q24 q30 (Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q33 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q36 := @Cash.Proof.hpos ℝ q14 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q30) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 7, 0⟩)
     (@Cash.Proof.epsR ℝ q14 q24) rfl
   have q39 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30) (Cash.Proof.leaf ⟨0, 7, 0⟩ q24)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q35 q36 (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39)
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
   have q42 := Grains.Proof.pre_pos _ 1 _ q41 Grains.Proof.eps_pos
   have q43 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) q42
   have q44 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
   have q45 := @Cash.Proof.aLeaf ℝ q14 q30 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.aj ℝ q14 q34 (Cash.Proof.leaf ⟨0, 7, 0⟩ q24)
   have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q40 q44 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
   let q48 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q49 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q48)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q49) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q49 rfl
   let q52 := Cash.Proof.pre q22 1 q48
   let q53 := Cash.Proof.pre q6 1 q52
   have q54 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.leaf ⟨0, 7, 0⟩ q52)
   have q55 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q15 q47 (Cash.Proof.mulR _ _ _ _ _ _ q50 q51 q54)
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q57 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q58 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (we a)) q56 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 (@we_nn P (Shape.prod K I) a)
   have q61 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q57)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q6 _ _ _ 64 q61) (@Eq.refl Bool true)
   have q63 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) q42
   have q64 := Cash.Proof.hmul _ _ _ _ _ q60 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) q62
   let q65 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (loss A)) q56 q66
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (@loss_nn E P D K I a true qi1 A)
   have q69 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q65)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   have q71 := Cash.Proof.hmul _ _ _ _ _ q68 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q70
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q57) rfl
   have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q14 5) (@Cash.Proof.normAtom ℝ q14 (we a)) q72
   have q74 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨5, 0, 0⟩ q57)
   have q75 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (loss A)) q73 q74
   have q76 := Cash.Proof.normAdd _ _ _ _ _ q75 (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q77 := @Cash.Proof.cLeaf ℝ q14 q57 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf ℝ q14 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q79 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
   have q80 := @Cash.Proof.cLeaf ℝ q14 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q78 q80 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q77 q81 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 ((stamp A).err)) (Cash.Proof.normNeg _ _ _ q76 q82) (@Cash.Proof.ajs ℝ _ _ _)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 (@fines E P D K I a true qi1 A)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
   have q86 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q79)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q65)
   let q89 := Cash.Proof.pre q22 1 q79
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q85 q87 (@Cash.Proof.aj ℝ q14 q88 q90)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q61 rfl
   let q93 := Cash.Proof.pre q22 1 q57
   let q94 := Cash.Proof.leaf ⟨0, 5, 0⟩ q93
   let q95 := Cash.Proof.node q88 q90
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q91 (@Cash.Proof.aj ℝ q14 q94 q95)
   let q97 := Cash.Proof.pre (stamp A).err 1 Cash.Proof.eps
   have q98 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q97)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   let q100 := Cash.Proof.pre q22 1 q97
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   have q102 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q94 q95) q101
   have q103 := Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q96 q99 q102)
   have q104 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q79)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q107 := @Cash.Proof.ajs ℝ q14 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q108 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q22) (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q105 q107
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q89) (@Eq.refl Bool true)
   have q111 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106
   have q112 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q106) q109 q110 q111
   have q113 := @Cash.Proof.ajs ℝ q14 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q114 := @Cash.Proof.cLeaf ℝ q14 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.left1 ℝ _ q88 q90 q106 Cash.Proof.z q88 q114 (@Cash.Proof.azr ℝ q14 q88)
   let q116 := Cash.Proof.node q94 q88
   have q117 := @Cash.Proof.left1 ℝ _ q94 q95 q106 q88 q116 q115 (@Cash.Proof.aj ℝ q14 q94 q88)
   have q118 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q101) q116
   have q119 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q103 (Cash.Proof.heqMul _ _ _ q108 q112) (Cash.Proof.both _ _ _ _ _ _ _ q113 q117 q118)
   have q120 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q71 q119 (@Cash.Proof.right1 ℝ _ _ q116 _ q94 _ (@Cash.Proof.right1 ℝ _ q94 q88 _ _ q94 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ q94)) (@Cash.Proof.aj ℝ _ _ q94))
   let q121 := Cash.Proof.pre q6 64 q24
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q121) (@Eq.refl Bool true)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q6 q100 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q97 _ q97 1 1 (@Cash.Proof.epsR ℝ q14 q97))) rfl
   let q124 := Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   let q125 := Cash.Proof.pre q6 64 (Cash.Proof.pre q22 2 q97)
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ q14 q124 q126)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.preR ℝ _ q6 q93 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q57 _ q57 1 1 (@Cash.Proof.epsR ℝ q14 q57))) rfl
   let q129 := Cash.Proof.pre q6 64 (Cash.Proof.pre q22 2 q57)
   have q130 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q124 q126) (Cash.Proof.leaf ⟨0, 5, 0⟩ q129)
   have q131 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q120 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q63 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q130)
   let q132 := q6 ^ 64
   let q133 := Cash.Proof.pre q132⁻¹ 1 Cash.Proof.eps
   have q134 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q133)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 (@Eq.refl Bool true)
   have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q4) (@Cash.Proof.normAtom ℝ q14 (q132⁻¹)) q135
   have q137 := Eq.trans (@Cash.Rules.div_rule ℝ q14 q4 q132) q136
   have q138 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (q22⁻¹)) q137 (@Cash.Proof.aj ℝ _ _ _)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q79) rfl
   let q140 := Cash.Proof.pre q4 1 q133
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q140) (@Eq.refl Bool true)
   let q142 := Cash.Proof.leaf ⟨7, 0, 0⟩ q79
   let q143 := Cash.Proof.leaf ⟨7, 0, 0⟩ q140
   have q144 := Cash.Proof.mulR _ _ _ _ _ _ q139 q141 (@Cash.Proof.aj ℝ q14 q142 q143)
   let q145 := Scale.dust P.s + q4 / q132
   have q146 := Cash.Proof.normMul _ q145 _ _ _ (@Cash.Proof.normNat ℝ q14 7) q138 q144
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q57) rfl
   have q148 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q14 4) (@Cash.Proof.normAtom ℝ q14 (we a)) q147
   let q149 := Cash.Proof.pre (b A) 1 Cash.Proof.eps
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   let q151 := Cash.Proof.leaf ⟨4, 0, 0⟩ q57
   have q152 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (b A)) q148 (@Cash.Proof.ajs ℝ q14 q150 q151)
   let q153 := Cash.Proof.node q150 q142
   have q154 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q150 q142) (@Cash.Proof.aj ℝ q14 q151 q153)
   have q155 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q151 q153) q143
   have q156 := Cash.Proof.normAdd _ _ _ _ _ q152 q146 (Cash.Proof.right0 _ _ _ _ _ q154 q155)
   have q157 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q79)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
   have q159 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q140)
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
   let q161 := Cash.Proof.pre q6 1 q79
   let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q161
   let q163 := Cash.Proof.pre q6 1 q140
   let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
   have q165 := Cash.Proof.mulR _ _ _ _ _ _ q158 q160 (@Cash.Proof.ajs ℝ q14 q162 q164)
   have q166 := Cash.Proof.normMul _ q145 _ _ _ (@Cash.Proof.normAtom ℝ q14 q6) q138 q165
   have q167 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q150 _ _ (@Cash.Proof.normAtom ℝ q14 (b A)) (@Cash.Proof.normAtom ℝ q14 ((stamp A).err)) (@Cash.Proof.aj ℝ _ q150 _)) q166
     (@Cash.Proof.both ℝ _ q150 _ q164 q162 _ _ _ (@Cash.Proof.ajs ℝ _ q150 q164) (@Cash.Proof.aj ℝ _ _ q162) (@Cash.Proof.aj ℝ _ _ _))
   have q168 := @Cash.Proof.cLeaf ℝ q14 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf ℝ q14 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
   have q171 := @Cash.Proof.both ℝ _ q164 q150 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q149) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q172 := @Cash.Proof.cLeaf ℝ q14 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q173 := @Cash.Proof.cLeaf ℝ q14 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q174 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q161
   have q176 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q97) q162 q174 q175 Cash.Proof.z Cash.Proof.z Cash.Proof.z q172 q173 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q171 q176 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q178 := @Cash.Proof.left0 ℝ _ q150 q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ q149) Cash.Proof.z q142 q169 (@Cash.Proof.azl ℝ q14 q142)
   let q179 := Cash.Proof.node q151 q170
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q151 q170) q178 (@Cash.Proof.aj ℝ q14 q179 q142)
   let q181 := Cash.Proof.node q175 q143
   have q182 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q143 q175) (@Cash.Proof.aj ℝ q14 q174 q181)
   have q183 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q179 q142) (Cash.Proof.node q174 q181)
   have q184 := Cash.Proof.normSub q5 _ _ _ _ q156 (Cash.Proof.normNeg q7 _ _ q167 q177) (Cash.Proof.both _ _ _ _ _ _ _ q180 q182 q183)
   have q186 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q57)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q186 rfl
   have q188 := @Cash.Proof.preB ℝ _ q6 q140 Cash.Proof.eps q140 1 64 (@Cash.Proof.epsR ℝ q14 q140)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q188 (@Eq.refl Bool true)
   let q190 := Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre q6 64 q57)
   let q191 := Cash.Proof.pre q6 65 q140
   let q192 := Cash.Proof.leaf ⟨0, 1, 0⟩ q191
   have q193 := Cash.Proof.mulL _ _ _ _ _ _ q187 q189 (@Cash.Proof.aj ℝ q14 q190 q192)
   have q194 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q79)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q194 rfl
   let q196 := Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre q6 64 q79)
   have q197 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q190 q192) q196
   have q198 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q97)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q198 rfl
   have q200 := Cash.Proof.preB q6 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q14 q79)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q200 rfl
   have q202 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q140)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q202 rfl
   let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 q79)
   let q205 := Cash.Proof.pre q6 64 q140
   let q206 := Cash.Proof.leaf ⟨7, 0, 0⟩ q205
   have q207 := Cash.Proof.mulL _ _ _ _ _ _ q201 q203 (@Cash.Proof.aj ℝ q14 q204 q206)
   let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 64 q97)
   let q209 := Cash.Proof.node q204 q206
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q199 q207 (@Cash.Proof.aj ℝ q14 q208 q209)
   have q211 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q193 q195 q197) q210 (@Cash.Proof.aj ℝ _ _ _)
   have q213 := Cash.Proof.preB q6 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
   have q215 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
   have q217 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q6 _ (@Cash.Proof.normAtom ℝ q14 q6)) q216
   have q218 := Cash.Proof.preB q6 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
   have q220 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q217 q214) q219
   have q221 := Cash.Proof.preB q6 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
   have q223 := Cash.Proof.preB q6 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
   have q225 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q220 q222) q224
   have q226 := Cash.Proof.preB q6 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
   have q228 := Cash.Proof.preL q6 _ _ _ 64 (@Cash.Proof.epsL ℝ q14 q133)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
   have q230 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 64 q133)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q231 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q225 q227) (@Cash.Proof.normAtom ℝ q14 (q132⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q229 q230
   have q232 := @Cash.Proof.preR ℝ _ q4 q133 Cash.Proof.eps q133 1 (@Cash.Proof.epsR ℝ q14 q133)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q6 q133 q48 q140 64 1 q232) (@Eq.refl Bool true)
   let q234 := Cash.Proof.pre q6 1 q48
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q234) (@Eq.refl Bool true)
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q234
   let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
   have q238 := Cash.Proof.mulL _ _ _ _ _ _ q235 q233 (@Cash.Proof.ajs ℝ q14 q236 q237)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q48) rfl
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q232) rfl
   let q241 := Cash.Proof.leaf ⟨7, 0, 0⟩ q48
   let q242 := Cash.Proof.leaf ⟨0, 7, 0⟩ q205
   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q239 q240 (@Cash.Proof.ajs ℝ q14 q241 q242)
   have q244 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q237 q236) (Cash.Proof.node q242 q241)
   have q245 := Cash.Proof.heqMul _ _ _ q231 (Cash.Proof.mulR _ _ _ _ _ _ q238 q243 q244)
   have q246 := @Cash.Proof.cLeaf ℝ q14 q205 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q247 := @Cash.Proof.left1 ℝ _ q204 q206 q242 Cash.Proof.z q204 q246 (@Cash.Proof.azr ℝ q14 q204)
   let q248 := Cash.Proof.node q208 q204
   have q249 := @Cash.Proof.left1 ℝ _ q208 q209 q242 q204 q248 q247 (@Cash.Proof.aj ℝ q14 q208 q204)
   have q250 := Cash.Proof.right0 _ _ _ _ _ q249 (@Cash.Proof.aj ℝ q14 q248 q241)
   have q251 := @Cash.Proof.cLeaf ℝ q14 q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q252 := @Cash.Proof.left1 ℝ _ q190 q192 q237 Cash.Proof.z q190 q251 (@Cash.Proof.azr ℝ q14 q190)
   let q253 := Cash.Proof.node q196 q236
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 (@Cash.Proof.aj ℝ q14 q196 q236) (@Cash.Proof.aj ℝ q14 q190 q253)
   have q255 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q190 q253) (Cash.Proof.node q248 q241)
   have q257 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q61) rfl
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q49) rfl
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q86) rfl
   let q260 := Cash.Proof.pre q6 64 q89
   let q261 := Cash.Proof.leaf ⟨7, 0, 0⟩ q260
   let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q263 := Cash.Proof.mulL _ _ _ _ _ _ q259 q258 (@Cash.Proof.aj ℝ q14 q261 q262)
   let q264 := Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre q6 64 q93)
   let q265 := Cash.Proof.node q261 q262
   have q266 := Cash.Proof.mulL _ _ _ _ _ _ q257 q263 (@Cash.Proof.aj ℝ q14 q264 q265)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q49 rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 64 q98) rfl
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 65 q86) rfl
   let q270 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 64 q100)
   let q271 := Cash.Proof.pre q6 65 q89
   let q272 := Cash.Proof.leaf ⟨0, 1, 0⟩ q271
   have q273 := Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@Cash.Proof.ajs ℝ q14 q270 q272)
   let q274 := Cash.Proof.leaf ⟨7, 0, 0⟩ q52
   have q275 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q272 q270) q274
   have q276 := Cash.Proof.mulL _ _ _ _ _ _ q266 (Cash.Proof.mulL _ _ _ _ _ _ q273 q267 q275) (@Cash.Proof.ajs ℝ _ _ _)
   let q278 := Cash.Proof.pre q6 64 Cash.Proof.eps
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q278) rfl
   have q280 := @Cash.Proof.epsL ℝ q14 (Cash.Proof.pre q6 65 Cash.Proof.eps)
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 rfl
   have q282 := Cash.Proof.mulR _ _ _ _ _ _ q279 q281 (@Cash.Proof.aj ℝ _ _ _)
   have q283 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q89)
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q283 rfl
   have q285 := Cash.Proof.preR q6 _ _ _ 65 (@Cash.Proof.epsR ℝ q14 q89)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
   let q287 := Cash.Proof.leaf ⟨0, 7, 0⟩ q260
   let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q271
   have q289 := Cash.Proof.mulR _ _ _ _ _ _ q284 q286 (@Cash.Proof.ajs ℝ q14 q287 q288)
   let q290 := Cash.Proof.leaf ⟨7, 0, 0⟩ q278
   let q291 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 Cash.Proof.eps)
   have q292 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q290 q288) (Cash.Proof.node q287 q291)
   have q293 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q14 q290 q288) (@Cash.Proof.ajs ℝ q14 q291 q287) q292
   have q294 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q282 q289 q293)
   have q295 := @Cash.Proof.cLeaf ℝ q14 q260 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q296 := @Cash.Proof.left0 ℝ _ q261 q262 q287 Cash.Proof.z q262 q295 (@Cash.Proof.azl ℝ q14 q262)
   let q297 := Cash.Proof.node q262 q291
   have q298 := @Cash.Proof.right0 ℝ _ q287 q291 q265 q262 q297 q296 (@Cash.Proof.aj ℝ q14 q262 q291)
   have q299 := Cash.Proof.left1 _ _ _ _ _ q298 (@Cash.Proof.aj ℝ q14 q264 q297)
   have q300 := @Cash.Proof.cLeaf ℝ q14 q271 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @Cash.Proof.left0 ℝ _ q272 q270 q288 Cash.Proof.z q270 q300 (@Cash.Proof.azl ℝ q14 q270)
   let q302 := Cash.Proof.node q290 q274
   have q303 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q274 q290) q301 (@Cash.Proof.aj ℝ q14 q302 q270)
   have q304 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q302 q270) (Cash.Proof.node q264 q297)
   have q306 := Cash.Proof.preL q6 _ _ _ 64 (@Cash.Proof.epsL ℝ q14 q24)
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q306 rfl
   have q308 := Cash.Proof.preB q22 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q14 q48)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q308 rfl
   let q310 := Cash.Proof.leaf ⟨7, 0, 0⟩ q121
   let q311 := Cash.Proof.pre q22 2 q48
   let q312 := Cash.Proof.leaf ⟨7, 0, 0⟩ q311
   have q313 := Cash.Proof.mulL _ _ _ _ _ _ q307 q309 (@Cash.Proof.ajs ℝ q14 q310 q312)
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q6 q100 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q97 _ q97 1 1 (@Cash.Proof.epsR ℝ q14 q97))) rfl
   have q315 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q312 q310) (Cash.Proof.leaf ⟨0, 1, 0⟩ q125)
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.preL ℝ _ q6 q93 q24 _ 64 (@Cash.Proof.preB ℝ _ q22 q57 _ q57 1 1 (@Cash.Proof.epsR ℝ q14 q57))) rfl
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q308) rfl
   have q318 := Cash.Proof.preL q6 _ _ _ 65 (@Cash.Proof.epsL ℝ q14 q24)
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q318 rfl
   let q320 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 q311)
   let q321 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 65 q24)
   have q322 := Cash.Proof.mulL _ _ _ _ _ _ q317 q319 (@Cash.Proof.aj ℝ q14 q320 q321)
   let q323 := Cash.Proof.node q320 q321
   have q324 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨4, 0, 0⟩ q129) q323
   have q325 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q313 q314 q315) (Cash.Proof.mulL _ _ _ _ _ _ q316 q322 q324) (@Cash.Proof.ajs ℝ _ _ _)
   have q327 := @Cash.Proof.aLeaf ℝ q14 q129 (⟨0, 5, 0⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q328 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   have q329 := Cash.Proof.right1 _ _ _ _ _ q327 (@Cash.Proof.aj ℝ q14 q323 q328)
   have q330 := @Cash.Proof.cLeaf ℝ q14 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q331 := @Cash.Proof.aLeaf ℝ q14 q121 (⟨0, 1, 0⟩) (⟨7, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   let q332 := Cash.Proof.leaf ⟨6, 0, 0⟩ q121
   have q333 := Cash.Proof.right1 _ _ _ _ _ q331 (@Cash.Proof.aj ℝ q14 q312 q332)
   let q334 := Cash.Proof.node q312 q332
   have q335 := Cash.Proof.both _ _ _ _ _ _ _ q333 q330 (@Cash.Proof.azr ℝ q14 q334)
   let q336 := Cash.Proof.node q323 q328
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ q329 q335 (@Cash.Proof.aj ℝ q14 q336 q334)
   have q339 := Cash.Proof.preB q22 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 q48)
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q6 _ _ _ 1 q339) rfl
   have q341 := Cash.Proof.preR q6 _ _ _ 65 (@Cash.Proof.epsR ℝ q14 q24)
   have q342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q341 rfl
   have q343 := Cash.Proof.mulR _ _ _ _ _ _ q340 q342 (@Cash.Proof.aj ℝ q14 q320 q321)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q6 q24 q93 _ 64 (@Cash.Proof.preB ℝ _ q22 _ q57 q57 1 1 (@Cash.Proof.epsL ℝ q14 q57))) rfl
   have q345 := Cash.Proof.mulR _ _ _ _ _ _ q344 q343 (@Cash.Proof.ajs ℝ q14 q328 q323)
   have q346 := Cash.Proof.preR q6 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q24)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q346 rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) q339 rfl
   have q349 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨6, 0, 0⟩ q278) q274 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) q332 q312 q334 q347 q348 (@Cash.Proof.ajs ℝ q14 q332 q312)
   have q350 := Cash.Proof.mulR _ _ _ _ _ _ q349 q345 (@Cash.Proof.ajs ℝ q14 q334 q336)
   have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q278) rfl
   have q355 := Cash.Proof.preB q6 _ _ _ 64 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q355 rfl
   have q357 := Cash.Proof.mulR _ _ _ _ _ _ q354 q356 (@Cash.Proof.aj ℝ _ _ q291)
   have q359 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 _ _ (Grains.Proof.nil q6) rfl
   let q360 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q361 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q360 q359 rfl
   have q362 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q360 q361 rfl
   have q363 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 Cash.Proof.eps q360 q362 rfl
   let q364 := Cash.Proof.leaf ⟨1, 0, 0⟩ q360
   have q365 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q360 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q364)
     (Grains.Proof.b_one 1000000 rfl) q363 rfl (@Cash.Proof.aj ℝ _ _ _)
   have q366 := @Cash.Proof.hpos ℝ q14 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 6, 0⟩)
     (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q360) rfl
   have q369 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q360)
   have q370 := Cash.Proof.hmul _ _ _ _ _ q365 q366 (Cash.Proof.mulL _ _ _ _ _ _ q367 q368 q369)
   have q371 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   have q372 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q371 rfl
   have q373 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q364
   have q374 := @Cash.Proof.aLeaf ℝ q14 q360 (⟨3, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q375 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q370 q372 (Cash.Proof.left1 _ _ _ _ _ q374 q373)
   have q377 := fun (q1 : ¬q5 ≤ q7) => have q185 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q184 (Cash.Proof.negLE _ _ _ q1) :); have q212 := (Cash.Proof.hmul _ _ _ _ _ q185 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q211 :);
     have q256 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q212 q245 (Cash.Proof.both _ _ _ _ _ _ _ q254 q250 q255) :); have q277 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q256 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q276 :);
     have q305 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q277 q294 (Cash.Proof.both _ _ _ _ _ _ _ q303 q299 q304) :); have q326 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q305 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q325 :);
     have q338 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q131 q326 q337 :); have q351 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q338 q350 :);
     have q352 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q64 q351 (@Cash.Proof.right1 ℝ _ _ _ _ q297 _ (@Cash.Proof.right0 ℝ _ _ q297 _ _ q297 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q297))
     (@Cash.Proof.aj ℝ _ _ q297)) :); have q353 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q55 q352 (@Cash.Proof.both ℝ _ _ _ _ q297 _ q291 _ (@Cash.Proof.right1 ℝ _ _ q274 _ _ _ (@Cash.Proof.cLeaf ℝ _ q52 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ q262 q291 _ _ q291 (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q291)) (@Cash.Proof.aj ℝ _ _ q291)) :);
     have q358 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q353 q357 :); have q376 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q358 q375 (@Cash.Proof.both ℝ _ _ _ _ q364 _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q360 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) :); (Cash.Proof.hfalse q376 :)
   exact Classical.byContradiction q377)

lemma wire (h : A.Together V T y) :
    V.wallet.wire a A.one ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,_⟩ := h.two
  rw [h.post.wire_two a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm (A.post T).fuel_fresh]
  erw [A.solo_beam i]
  exact (h.fit.cable i y h.pre (h.dis i) (live_right (y.live_beam a h.sub))
    (A.post T).fuel_fresh).trans
    (le_add_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : ℝ := Nat.cast P.s.G
                                 let q3 := Shape.vol (Shape.prod K I)
                                 have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                 have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                 have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                 have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q9 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q7 q8) Grains.Proof.eps_pos
                                 let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q11 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g (Shape.prod K I))
                                 have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                 have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q12)
                                 have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12))
                                 have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                                 have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                                 have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                                 have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
                                 have q19 := Grains.Proof.pre_pos _ 1 _ q18 Grains.Proof.eps_pos
                                 let q20 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                 let q21 := Scale.H P.s
                                 have q22 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q20)
                                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                 have q24 := Cash.Proof.hmul _ _ _ _ _ q11 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q23
                                 have q25 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q7 q8) Grains.Proof.eps_pos
                                 let q26 := q2 ^ 64
                                 let q27 := Cash.Proof.pre q26⁻¹ 1 Cash.Proof.eps
                                 have q28 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q27)
                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                                 have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 (q26⁻¹)) q29
                                 have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (q21⁻¹)) (Eq.trans (@Cash.Rules.div_rule ℝ q10 q3 q26) q30) (@Cash.Proof.aj ℝ _ _ _)
                                 let q32 := Cash.Proof.pre q21⁻¹ 1 Cash.Proof.eps
                                 have q33 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q32)
                                 have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                 let q35 := Cash.Proof.pre q3 1 q27
                                 have q36 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q35)
                                 have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                                 let q38 := Cash.Proof.pre q2 1 q32
                                 let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                 let q40 := Cash.Proof.pre q2 1 q35
                                 let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                 have q42 := Cash.Proof.mulR _ _ _ _ _ _ q34 q37 (@Cash.Proof.ajs ℝ q10 q39 q41)
                                 have q43 := Cash.Proof.normMul _ (Scale.dust P.s + q3 / q26) _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q31 q42
                                 have q44 := @Cash.Proof.cLeaf ℝ q10 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q45 := @Cash.Proof.cLeaf ℝ q10 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q46 := @Cash.Proof.both ℝ _ q41 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                                 have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (Cash.Proof.normNeg _ _ _ q43 q46) (@Cash.Proof.azl ℝ _ _)
                                 have q49 := @Cash.Proof.preB ℝ _ q2 q35 Cash.Proof.eps q35 1 64 (@Cash.Proof.epsR ℝ q10 q35)
                                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
                                 have q51 := Cash.Proof.preB q2 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q10 q32)
                                 have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
                                 let q53 := Cash.Proof.pre q2 65 q35
                                 have q54 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 65 q32))
                                 have q56 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                 have q58 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q10 q2)) q57
                                 have q59 := Cash.Proof.preB q2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                 have q61 := Cash.Proof.preB q2 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                 have q63 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q58 q60) q62
                                 have q64 := Cash.Proof.preB q2 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                 have q66 := Cash.Proof.preB q2 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                 have q68 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q63 q65) q67
                                 have q69 := Cash.Proof.preB q2 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                 have q71 := Cash.Proof.preL q2 _ _ _ 64 (@Cash.Proof.epsL ℝ q10 q27)
                                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                 have q73 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 64 q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q74 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q70) (@Cash.Proof.normAtom ℝ q10 (q26⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q72 q73
                                 have q75 := @Cash.Proof.preR ℝ _ q3 q27 Cash.Proof.eps q27 1 (@Cash.Proof.epsR ℝ q10 q27)
                                 have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q27 q20 q35 64 1 q75) (@Eq.refl Bool true)
                                 let q77 := Cash.Proof.pre q2 1 q20
                                 have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q77) (@Eq.refl Bool true)
                                 have q79 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
                                 have q80 := Cash.Proof.heqMul _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q78 q76 q79)
                                 have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q20 _ _ 1 q22) rfl
                                 have q83 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q32)
                                 have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 65 q83) (@Eq.refl Bool true)
                                 let q85 := Cash.Proof.pre q21 1 q20
                                 let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q85)
                                 let q87 := Cash.Proof.pre q21 1 q32
                                 let q88 := Cash.Proof.pre q2 65 q87
                                 have q89 := @Cash.Proof.ajs ℝ q10 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                                 have q91 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q2 65 Cash.Proof.eps)
                                 have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                                 have q93 := @Cash.Proof.preR ℝ _ q2 q87 Cash.Proof.eps q87 65 (@Cash.Proof.epsR ℝ q10 q87)
                                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
                                 let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 65 Cash.Proof.eps)
                                 have q96 := @Cash.Proof.ajs ℝ q10 q95 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                 have q97 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q32)
                                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                 have q99 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q100 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q21) (@Cash.Proof.normAtom ℝ q10 (q21⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q98 q99
                                 have q101 := Cash.Proof.heqMul _ _ _ q100 (Cash.Proof.mulL _ _ _ _ _ _ q92 q94 q96)
                                 have q103 := Cash.Proof.preB q2 _ _ _ 1 64 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
                                 have q105 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q85 q85 1 (@Cash.Proof.epsL ℝ q10 q85)
                                 have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
                                 have q107 := Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@Cash.Proof.ajs ℝ q10 q95 q86)
                                 have q110 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre q2 64 Cash.Proof.eps)
                                 have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q110 rfl
                                 have q113 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                 have q114 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q116 := fun (q1 : ¬0 ≤ q2 * Scale.fee P.s q3) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q55 := (Cash.Proof.hmul _ _ _ _ _ q48
                                   (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q50 q52 q54) :); have q81 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q55 q80 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                   (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q81
                                   (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q82 q84 q89) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q90 q101 (@Cash.Proof.both ℝ _ _ q86 _ q95 _ _ _
                                   (@Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ q86 q95) (@Cash.Proof.azl ℝ _ _)) :); have q108 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                   (⟨1, 0, 0⟩) _ q25 rfl) q102 q107 :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q24 q108 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q85 _ _ (@Eq.refl Bool true))
                                   (@Cash.Proof.azr ℝ _ _)) :); have q112 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q109 q111 :);
                                   (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q112 q113 q114) :)
                                 exact Classical.byContradiction q116)))

end Together
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
