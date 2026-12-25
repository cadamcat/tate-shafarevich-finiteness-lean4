-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Launch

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

lemma Stage.Model.project {S T : D.Stage} (g : S.Model T)
    {K I : Shape P.g} (a : Bundle P.W (K.prod I)) (x : D.Draw a.slots) (u : x.box ⊆ T.box) (v r) :
    S.wallet.q.cost v (a.proj 0 r) =
      T.τ.q (D.mode v) (widen (T.foot + tap (right (x.beam a)) r)) := by
  rw [g.cost v (a.proj 0 r) x u,watch,Draw.show_starts]
  simp only [Bundle.proj]
  erw [x.starts_const 0,test_exact,Test.exact_pull,← add_assoc,← map_add,T.restore u]
  simp only [map_add,tap,widen_exact]
  rfl

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

lemma hot (v : E.Mode) {r : ℝ} (p : 0 ≤ r) :
    (A.cut.foyer T).q v (widen ((A.cut.tape T).dil r)) ≤
      T.τ.q v (widen (T.foot + tap A.img r)) + r * dues D I + 5*r*P.s.dust := by
  have g := ((h.feasible.good h.g.toSafe).dil r).valid v
  rw [Cut.tape_dil,Cut.hold,tray_give] at g ⊢
  have b := h.bootW (h.fire r) v (r*m D) (2*r)
  have j := h.launch 0 r p (by simpa)
  rw [zero_add,zero_add] at j
  have c := b.useW j (Test.widen_mono (add_le_add (add_le_add
    (add_le_add (Test.both (T.base_le _) h.src) le_rfl) le_rfl) le_rfl))
  refine ((c.down Test.snd_le).bound g).trans ?_
  unfold dues
  exact le_of_eq (by ring)

lemma gain (v : E.Place) {r : ℝ} (p : 0 ≤ r) :
    T.τ.gap (T.foot + tap A.img r) v ≤
      (A.cut.foyer T).gain (A.cut.tape T) v + 21*r*P.s.fee I.vol := by
  have j : T.τ.p (T.foot + tap A.img r) = r * A.spark T := by
    simpa [Arm.spark] using h.g.good.H_at (.le h.img) p
  have g := h.feasible.good h.g.toSafe
  have k := g.le_gain v p
  rw [gap,g.scale p,← Cut.charge] at k
  rw [gap,j]
  have q : 5*r*P.s.dust ≤ 5*r*P.s.fee I.vol := mul_le_mul_of_nonneg_left
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps))
         have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol I)) q3 q4
         have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Shape.vol_nonneg P.g I)
         let q7 : ℝ := Nat.cast P.s.G
         have q8 := @Cash.Rules.div_rule ℝ q2 (Shape.vol I) (q7 ^ 64 :)
         have q9 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (q7 ^ 64)⁻¹ 1 Cash.Proof.eps :)
         have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Shape.vol I) _ _ _ 1 q9) (@Eq.refl Bool true)
         have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q2 ((q7 ^ 64)⁻¹ :)) q10
         have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) (Eq.trans q8 q11) (@Cash.Proof.aj ℝ _ _ _)
         have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Shape.vol I) 1 (Cash.Proof.pre (q7 ^ 64)⁻¹ 1 Cash.Proof.eps) :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         have q16 := Cash.Proof.normNeg (Scale.dust P.s + Shape.vol I / q7 ^ 64 :) _ _ q12 q15
         have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) q16 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.azl ℝ _ _))
         have q19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
         have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q19
         have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
         have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
         have q24 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q22 q23) Grains.Proof.eps_pos
         have q25 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Shape.vol I) 1 (Cash.Proof.pre (q7 ^ 64)⁻¹ 1 Cash.Proof.eps) :)
         have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q7 _ _ _ 64 q25) (@Eq.refl Bool true)
         have q28 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
         have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q7 _ (@Cash.Proof.normAtom ℝ _ q7)) q29
         have q31 := Cash.Proof.preB q7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
         have q33 := Cash.Proof.preB q7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
         have q35 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) q34
         have q36 := Cash.Proof.preB q7 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
         have q38 := Cash.Proof.preB q7 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
         have q40 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q35 q37) q39
         have q41 := Cash.Proof.preB q7 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
         have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q7 _ _ _ 64 q9) rfl
         have q44 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 64 (Cash.Proof.pre (q7 ^ 64)⁻¹ 1 Cash.Proof.eps)) :) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q45 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q42) (@Cash.Proof.normAtom ℝ q2 ((q7 ^ 64)⁻¹ :)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) q43 q44
         have q46 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps)
         have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
         have q48 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (q7 ^ 64)⁻¹ 1 Cash.Proof.eps :)
         have q49 := Cash.Proof.preL q7 _ _ _ 64 (Cash.Proof.preR (Shape.vol I) _ _ _ 1 q48)
         have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
         have q51 := Cash.Proof.mulL _ _ _ _ _ _ q47 q50 (@Cash.Proof.aj ℝ _ _ _)
         have q53 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q55 := fun (q1 : ¬Scale.dust P.s ≤ Scale.fee P.s (Shape.vol I)) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hmul _ _ _ _ _ q18 (Grains.Proof.pos
           (⟨1, 0, 0⟩) _ q24 rfl) q26 :); have q52 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 (Cash.Proof.heqMul _ _ _ q45 q51) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
           (@Cash.Proof.azr ℝ _ _)) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q52 q53 :); (Cash.Proof.hfalse q54 :)
         exact Classical.byContradiction q55)) (by positivity)
  linarith only [k,h.hot (some v) p, mul_le_mul_of_nonneg_left h.floor p, q]

lemma rebate {S : D.Stage} (g : S.Model T) :
    S.wallet.q.rebate P.s.B a ≤ A.cut.rebate T + purse (P := P) K I := by
  calc
    _ ≤ ∑ v, P.K.wt v * ((A.cut.foyer T).gain (A.cut.tape T) (D.place v) +
        21*P.s.B*P.s.fee I.vol) := by
      apply Finset.sum_le_sum
      intro v _
      refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
      rw [g.project a A.x h.sub,g.project a A.x h.sub]
      have c := h.gain (D.place v) P.s.B_pos.le
      rw [gap] at c
      let X := T.foot + tap A.img P.s.B
      have e : T.τ.q none (widen X) = T.τ.p X := congrArg (T.τ.q none) (Test.widen_plain X)
      change T.τ.q none (widen X) - T.τ.q (some (D.place v)) (widen X) ≤ _
      rwa [e]
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add le_rfl ?_

      have i : 0 ≤ 21*P.s.B*P.s.fee I.vol :=
        mul_nonneg (by have := P.s.B_pos; positivity) (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                           have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                           have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                           have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                           have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                           have q7 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q5 q6) Grains.Proof.eps_pos
                                                           let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                           let q10 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
                                                           have q11 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Shape.vol I)) q9 q11
                                                           have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (@Shape.vol_nonneg P.g I)
                                                           have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                           have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q14)
                                                           have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14))
                                                           have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                                           have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                                           have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                                           have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                                           have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
                                                           let q22 := Scale.H P.s
                                                           have q23 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q10)
                                                           have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                           have q25 := Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q24
                                                           let q26 : ℝ := Nat.cast P.s.G
                                                           let q27 := q26 ^ 64
                                                           let q28 := Cash.Proof.pre q27⁻¹ 1 Cash.Proof.eps
                                                           have q29 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q28)
                                                           have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                           have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q8 (q27⁻¹)) q30
                                                           have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Shape.vol I) q27) q31
                                                           have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q22⁻¹)) q32 (@Cash.Proof.aj ℝ _ _ _)
                                                           let q34 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
                                                           have q35 := @Cash.Proof.cLeaf ℝ q8 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           let q36 := Cash.Proof.pre (Shape.vol I) 1 q28
                                                           have q37 := @Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                           have q39 := Cash.Proof.normNeg (Scale.dust P.s + Shape.vol I / q27) _ _ q33 q38
                                                           have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q39 (@Cash.Proof.azl ℝ _ _)
                                                           have q42 := Cash.Proof.preR q26 _ _ _ 64 (@Cash.Proof.epsR ℝ q8 q34)
                                                           have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                                           have q44 := @Cash.Proof.preR ℝ _ q26 q36 Cash.Proof.eps q36 64 (@Cash.Proof.epsR ℝ q8 q36)
                                                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 (@Eq.refl Bool true)
                                                           have q46 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q26 64 q34)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q26 64 q36))
                                                           have q48 := Cash.Proof.preB q26 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                           have q50 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q26 _ (@Cash.Proof.normAtom ℝ _ q26)) q49
                                                           have q51 := Cash.Proof.preB q26 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                                           have q53 := Cash.Proof.preB q26 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                                           have q55 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q52) q54
                                                           have q56 := Cash.Proof.preB q26 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                                           have q58 := Cash.Proof.preB q26 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                           have q60 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q55 q57) q59
                                                           have q61 := Cash.Proof.preB q26 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                           have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                           have q63 := Cash.Proof.preL q26 _ _ _ 64 (@Cash.Proof.epsL ℝ q8 q28)
                                                           have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                           have q65 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q26 64 q28)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                           have q66 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q62) (@Cash.Proof.normAtom ℝ q8 (q27⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) q64 q65
                                                           have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
                                                           have q68 := @Cash.Proof.preR ℝ _ (Shape.vol I) q28 Cash.Proof.eps q28 1 (@Cash.Proof.epsR ℝ q8 q28)
                                                           have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q26 q28 q10 q36 64 q68) (@Eq.refl Bool true)
                                                           have q70 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ _ _ _)
                                                           have q72 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q34)
                                                           have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q26 _ _ _ 64 q72) (@Eq.refl Bool true)
                                                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
                                                           let q75 := Cash.Proof.pre q22 1 q34
                                                           let q76 := Cash.Proof.pre q26 64 q75
                                                           have q77 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q10))
                                                           have q79 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q34)
                                                           have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                           have q81 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                           have q82 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q22) (@Cash.Proof.normAtom ℝ q8 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q80 q81
                                                           let q83 := Cash.Proof.pre q26 64 Cash.Proof.eps
                                                           have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q83) rfl
                                                           have q85 := @Cash.Proof.preR ℝ _ q26 q75 Cash.Proof.eps q75 64 (@Cash.Proof.epsR ℝ q8 q75)
                                                           have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                                                           have q87 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
                                                           have q88 := Cash.Proof.heqMul _ _ _ q82 (Cash.Proof.mulL _ _ _ _ _ _ q84 q86 q87)
                                                           have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q83) rfl
                                                           have q93 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                           have q94 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q96 := fun (q1 : ¬0 ≤ Scale.fee P.s (Shape.vol I)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :);
                                                             have q47 := (Cash.Proof.hmul _ _ _ _ _ q41 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q46) :);
                                                             have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 (Cash.Proof.heqMul _ _ _ q66 q70) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q78 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q71
                                                             (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q77) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q78 q88
                                                             (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                             have q90 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q89 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                             (@Cash.Proof.azr ℝ _ _)) :); have q92 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) q90 q91 :);
                                                             (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q92 q93 q94) :)
                                                           exact Classical.byContradiction q96))
      refine (mul_le_mul_of_nonneg_right P.wt_le i).trans ?_
      have f : 0 ≤ P.s.fee I.vol := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                        have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                        have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                        have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q7 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q5 q6) Grains.Proof.eps_pos
                                        let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        let q10 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
                                        have q11 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Shape.vol I)) q9 q11
                                        have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (@Shape.vol_nonneg P.g I)
                                        have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                        have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q14)
                                        have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14))
                                        have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                        have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                        have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
                                        have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                        have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
                                        let q22 := Scale.H P.s
                                        have q23 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q10)
                                        have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                        have q25 := Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q24
                                        let q26 : ℝ := Nat.cast P.s.G
                                        let q27 := q26 ^ 64
                                        let q28 := Cash.Proof.pre q27⁻¹ 1 Cash.Proof.eps
                                        have q29 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q28)
                                        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                        have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q8 (q27⁻¹)) q30
                                        have q32 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Shape.vol I) q27) q31
                                        have q33 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (q22⁻¹)) q32 (@Cash.Proof.aj ℝ _ _ _)
                                        let q34 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
                                        have q35 := @Cash.Proof.cLeaf ℝ q8 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let q36 := Cash.Proof.pre (Shape.vol I) 1 q28
                                        have q37 := @Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q38 := Cash.Proof.both _ _ _ _ _ _ _ q35 q37 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                        have q39 := Cash.Proof.normNeg (Scale.dust P.s + Shape.vol I / q27) _ _ q33 q38
                                        have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q39 (@Cash.Proof.azl ℝ _ _)
                                        have q42 := Cash.Proof.preR q26 _ _ _ 64 (@Cash.Proof.epsR ℝ q8 q34)
                                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                                        have q44 := @Cash.Proof.preR ℝ _ q26 q36 Cash.Proof.eps q36 64 (@Cash.Proof.epsR ℝ q8 q36)
                                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 (@Eq.refl Bool true)
                                        have q46 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q26 64 q34)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q26 64 q36))
                                        have q48 := Cash.Proof.preB q26 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                        have q50 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q26 _ (@Cash.Proof.normAtom ℝ _ q26)) q49
                                        have q51 := Cash.Proof.preB q26 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                        have q53 := Cash.Proof.preB q26 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                        have q55 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q52) q54
                                        have q56 := Cash.Proof.preB q26 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                        have q58 := Cash.Proof.preB q26 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                        have q60 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q55 q57) q59
                                        have q61 := Cash.Proof.preB q26 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                        have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                        have q63 := Cash.Proof.preL q26 _ _ _ 64 (@Cash.Proof.epsL ℝ q8 q28)
                                        have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                        have q65 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q26 64 q28)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                        have q66 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q62) (@Cash.Proof.normAtom ℝ q8 (q27⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) q64 q65
                                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q10) rfl
                                        have q68 := @Cash.Proof.preR ℝ _ (Shape.vol I) q28 Cash.Proof.eps q28 1 (@Cash.Proof.epsR ℝ q8 q28)
                                        have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q26 q28 q10 q36 64 q68) (@Eq.refl Bool true)
                                        have q70 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ _ _ _)
                                        have q72 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q8 q34)
                                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q26 _ _ _ 64 q72) (@Eq.refl Bool true)
                                        have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
                                        let q75 := Cash.Proof.pre q22 1 q34
                                        let q76 := Cash.Proof.pre q26 64 q75
                                        have q77 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q10))
                                        have q79 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q34)
                                        have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                        have q81 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                        have q82 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q22) (@Cash.Proof.normAtom ℝ q8 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q80 q81
                                        let q83 := Cash.Proof.pre q26 64 Cash.Proof.eps
                                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q8 q83) rfl
                                        have q85 := @Cash.Proof.preR ℝ _ q26 q75 Cash.Proof.eps q75 64 (@Cash.Proof.epsR ℝ q8 q75)
                                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                                        have q87 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q76)
                                        have q88 := Cash.Proof.heqMul _ _ _ q82 (Cash.Proof.mulL _ _ _ _ _ _ q84 q86 q87)
                                        have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q83) rfl
                                        have q93 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                        have q94 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have q96 := fun (q1 : ¬0 ≤ Scale.fee P.s (Shape.vol I)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (Cash.Proof.negLE _ _ _ q1) :); have q47 := (Cash.Proof.hmul _ _ _ _ _ q41
                                          (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q46) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 (Cash.Proof.heqMul _ _ _ q66 q70)
                                          (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                          have q78 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q71 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q77) :);
                                          have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q78 q88 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true))
                                          (@Cash.Proof.azr ℝ _ _)) :); have q90 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q89 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                          (@Cash.Proof.azr ℝ _ _)) :); have q92 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q7 rfl) q90 q91 :);
                                          (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q92 q93 q94) :)
                                        exact Classical.byContradiction q96)
      unfold purse
      rw [← mul_assoc,Shape.vol_prod]
      exact mul_le_mul (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : ℝ := Nat.cast P.s.l
                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
                            let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre P.s.B 1 Cash.Proof.eps)
                            have q6 := Cash.Proof.mLeaf _ _ _ (⟨21, 0, 0⟩) (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) q5 rfl
                            have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 21) (@Cash.Proof.normAtom ℝ q4 P.s.B) q6
                            have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q5) rfl
                            have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q7 q8
                            let q10 : ℝ := Cash.Proof.pre (Nat.cast P.s.G) 1 Cash.Proof.eps
                            have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast P.s.G)) q11
                            have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨21, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre P.s.B 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                            have q15 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre P.s.B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 P.s.B) q15
                            have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre P.s.B 1 Cash.Proof.eps))
                            have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q16 q17
                            have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Scale.B_le P.s)
                            have q20 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                            have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q20
                            have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                            have q23 := Grains.Proof.pre_pos _ 1 _ q22 Grains.Proof.eps_pos
                            have q24 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) q24 rfl
                            have q26 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre P.s.B 1 Cash.Proof.eps)
                            have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨21, 0, 0⟩) (⟨0, 21, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q26) rfl
                            let q28 := Cash.Proof.pre q2 2 Cash.Proof.eps
                            have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 21, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre P.s.B 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨21, 0, 0⟩ q28)
                            have q30 := Cash.Proof.hmul _ _ _ _ _ q19 (Grains.Proof.pos (⟨21, 0, 0⟩) _ q23 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q25 q29)
                            have q32 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                            have q33 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                            have q34 := Grains.Proof.step _ _ _ q32 q33 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast P.s.G)) rfl
                            have q35 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q10 q34 rfl
                            have q36 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 2 0 _ 1022 Cash.Proof.eps q10 q35 rfl
                            have q37 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q20 0 0 _ 1022 q28 q10 q36 rfl
                            have q38 := Grains.Proof.repay 1000000 1022 13 q28 q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28) (Cash.Proof.leaf
                              ⟨1, 0, 0⟩ q10)) (Grains.Proof.b_one 1000000 rfl) q37 rfl (@Cash.Proof.aj ℝ _ _ _)
                            have q39 := @Cash.Proof.hpos ℝ q4 (⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                            have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                              (⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 21, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                            have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                              (⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
                            have q42 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 21, 0⟩ q28) (Cash.Proof.leaf ⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q10)
                            have q43 := Cash.Proof.hmul _ _ _ _ _ q38 q39 (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
                            have q44 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q32 q33) Grains.Proof.eps_pos
                            have q45 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999979, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q44 rfl
                            have q46 := @Cash.Proof.aLeaf ℝ q4 q10 (⟨21, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                              (⟨999999999999999999999999999999999999999999999999999999999999999999999999999979, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                            have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 21, 0⟩ q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                            have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q43 q45 (Cash.Proof.left1 _ _ _ _ _ q46 q47)
                            have q50 := fun (q1 : ¬q2 * (21 * P.s.B) ≤ Nat.cast P.s.G) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q12 q13) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                              have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q14 q30 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                              (@Cash.Proof.aj ℝ _ _ _)) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q48 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ rfl)
                              (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q49 :)
                            exact Classical.byContradiction q50)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := Shape.vol K + Shape.vol I
                                                                       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                       have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps))
                                                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Shape.vol K)) q4 q5
                                                                       have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Shape.vol_nonneg P.g K)
                                                                       let q8 : ℝ := Nat.cast P.s.G
                                                                       let q9 := q8 ^ 64
                                                                       have q10 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps)
                                                                       have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Shape.vol I) _ _ _ 1 q10) (@Eq.refl Bool true)
                                                                       have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q3 (q9⁻¹)) q11
                                                                       have q13 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Shape.vol I) q9) q12
                                                                       have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Scale.H P.s)⁻¹)) q13 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q15 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                         (Shape.vol I) 1 Cash.Proof.eps))
                                                                       have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Shape.vol K)) (@Cash.Proof.normAtom ℝ q3 (Shape.vol I)) q15
                                                                       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Shape.vol K) _ _ _ 1 q10) (@Eq.refl Bool true)
                                                                       have q18 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol I) 1 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                         (Cash.Proof.pre (Shape.vol K) 1 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps)))
                                                                       have q19 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q3 (q9⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q11 q17 q18)
                                                                       have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Scale.H P.s)⁻¹)) (Eq.trans (@Cash.Rules.div_rule ℝ q3 q2 q9) q19) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Shape.vol K) 1 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                       have q24 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Shape.vol I) 1 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                       have q26 := Cash.Proof.normNeg (Scale.dust P.s + q2 / q9) _ _ q20 q25
                                                                       have q27 := Cash.Proof.normSub (Scale.dust P.s + Shape.vol I / q9) _ _ _ _ q14 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q21
                                                                         (@Cash.Proof.azr ℝ _ _)) q24 (@Cash.Proof.azr ℝ _ _))
                                                                       have q29 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                       have q30 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q29
                                                                       have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                       have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                         (Scale.grain P.s)))))
                                                                       have q33 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                       have q34 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q32 q33) Grains.Proof.eps_pos
                                                                       have q35 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Shape.vol K) 1 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps))
                                                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q8 _ _ _ 64 q35) (@Eq.refl Bool true)
                                                                       have q38 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                                       have q40 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q8 _ (@Cash.Proof.normAtom ℝ _ q8)) q39
                                                                       have q41 := Cash.Proof.preB q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                                       have q43 := Cash.Proof.preB q8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                                                       have q45 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q42) q44
                                                                       have q46 := Cash.Proof.preB q8 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                                       have q48 := Cash.Proof.preB q8 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                                       have q50 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q45 q47) q49
                                                                       have q51 := Cash.Proof.preB q8 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                                       have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                                                       have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q8 _ _ _ 64 q10) rfl
                                                                       have q54 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 64 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                       have q55 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q52) (@Cash.Proof.normAtom ℝ q3 (q9⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q53 q54
                                                                       have q56 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps)
                                                                       have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
                                                                       have q58 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre q9⁻¹ 1 Cash.Proof.eps)
                                                                       have q59 := Cash.Proof.preL q8 _ _ _ 64 (Cash.Proof.preR (Shape.vol K) _ _ _ 1 q58)
                                                                       have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
                                                                       have q61 := Cash.Proof.mulL _ _ _ _ _ _ q57 q60 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q63 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q65 := fun (q1 : ¬Scale.fee P.s (Shape.vol I) ≤ Scale.fee P.s q2) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                         have q37 := (Cash.Proof.hmul _ _ _ _ _ q28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q34 rfl) q36 :); have q62 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37
                                                                         (Cash.Proof.heqMul _ _ _ q55 q61) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :);
                                                                         have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q62 q63 :); (Cash.Proof.hfalse q64 :)
                                                                       exact Classical.byContradiction q65)) f (by positivity)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
