-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Mist
public import OAI.NumberTheory.EllipticRank.LEX.Bounce
public import OAI.NumberTheory.EllipticRank.Inv.Pay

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

namespace Ready

variable (R : D.Ready) {α : Shape P.g}

lemma trampoline (R : D.Ready) (h : α.vol ≤ P.s.H) (f)
    {x} (hx : D.machine.Typed α x) {b : ℝ} (hb : |b| ≤ 1) :
    Trampoline f (D.machine.dummy α) x (D.machine.T f α x)
      (fun z => D.machine.T f α z.sym)
      (D.machine.delay * b) b α.vol (P.s.fee α.vol) (2 * P.s.dust) where
  xknown := R.works.known _ _ _ hx
  pknown z := R.works.known _ _ _ (R.works.dummy_typed _ z)
  copy z τ := by
    simpa using R.works.capacity _ _ (R.typed_add hx (R.works.dummy_typed _ z))
      0 1 zero_le_one τ
  active z ne := R.active α h f z ne
  forward z τ := by
    have hz := R.works.dummy_typed α z
    exact (R.T_add f hx hz).symm.tap
      ((R.forward α h f _ (R.typed_add hx hz) 1 b τ).mono
        (mul_le_mul_of_nonneg_right (by rw [abs_one];linarith only [hb]) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                              have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) q3
                                                                              have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                                                                              have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                                              have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                              have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
                                                                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                              have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                (Scale.grain P.s)))))
                                                                              have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                (Scale.grain P.s)))))
                                                                              have q13 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                (Scale.grain P.s)))))
                                                                              have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13)
                                                                              have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13))
                                                                              have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                              have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                              have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                              have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                                                                              have q20 := Grains.Proof.pre_pos _ 1 _ q19 Grains.Proof.eps_pos
                                                                              have q21 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                                                                              have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q21) rfl
                                                                              have q24 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                                                                              have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.H P.s) _ _ _ 1 q24) rfl
                                                                              have q26 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                                                ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                              have q27 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) (Grains.Proof.pos
                                                                                (⟨1, 0, 0⟩) _ q20 rfl) q25 q26
                                                                              have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                              have q29 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                                                                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                                              have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre
                                                                                (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)))
                                                                              have q32 := Cash.Proof.heqMul _ _ _ q27 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31)
                                                                              have q34 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                              have q35 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q37 := fun (q1 : ¬0 ≤ Scale.dust P.s) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                have q23 := (Cash.Proof.hmul _ _ _ _ _ q7 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q22 :); have q33 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q23 q32
                                                                                (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                                have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q34 q35 :); (Cash.Proof.hfalse q36 :)
                                                                              exact Classical.byContradiction q37))))
  up z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) 1 0 τ
    rw [add_zero,mul_zero,abs_one,abs_zero] at j
    exact j.mono (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q4
                      have q6 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.normAtom ℝ _ _)
                        (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q5 q6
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
                      have q22 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                      have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q22) rfl
                      have q25 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.H P.s) _ _ _ 1 q25) rfl
                      have q27 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q28 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Scale.H P.s)) (@Cash.Proof.normAtom ℝ q3 ((Scale.H P.s)⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q26 q27
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q30 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                      have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
                      have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)))
                      have q33 := Cash.Proof.heqMul _ _ _ q28 (Cash.Proof.mulL _ _ _ _ _ _ q29 q31 q32)
                      have q35 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                      have q36 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q38 := fun (q1 : ¬(1 + 0) * Scale.dust P.s ≤ 2 * Scale.dust P.s) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q24 := (Cash.Proof.hmul _ _ _ _ _ q8
                        (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q23 :); have q34 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q24 q33 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                        (@Cash.Proof.azr ℝ _ _)) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q34 q35 q36 :); (Cash.Proof.hfalse q37 :)
                      exact Classical.byContradiction q38))
  down z τ := by
    have j := R.forward α h f _ (R.works.dummy_typed _ z) (-1) (-b) τ

    rw [← neg_add,mul_neg,abs_neg,abs_neg,abs_one] at j
    exact j.mono (mul_le_mul_of_nonneg_right (by linarith only [hb]) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) q3
                                                                          have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                                                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                                                          have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                          have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
                                                                          have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                          have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q13 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13)
                                                                          have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13))
                                                                          have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                          have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                          have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                                                                          have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                                                                          have q20 := Grains.Proof.pre_pos _ 1 _ q19 Grains.Proof.eps_pos
                                                                          have q21 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                                                                          have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q21) rfl
                                                                          have q24 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                                                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.H P.s) _ _ _ 1 q24) rfl
                                                                          have q26 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf
                                                                            ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                          have q27 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) (Grains.Proof.pos
                                                                            (⟨1, 0, 0⟩) _ q20 rfl) q25 q26
                                                                          have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                          have q29 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                                                                          have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                                          have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre
                                                                            (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)))
                                                                          have q32 := Cash.Proof.heqMul _ _ _ q27 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31)
                                                                          have q34 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                          have q35 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q37 := fun (q1 : ¬0 ≤ Scale.dust P.s) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                                            have q23 := (Cash.Proof.hmul _ _ _ _ _ q7 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q22 :); have q33 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q23 q32
                                                                            (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                            have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q34 q35 :); (Cash.Proof.hfalse q36 :)
                                                                          exact Classical.byContradiction q37)))

lemma reverse (R : D.Ready) (h : α.vol ≤ P.s.H) {x} (hx : D.machine.Typed α x)
    {τ : E.Trace} {G} (g : τ.Good G) (l : τ.Live G x)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G x ≤ (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x) +
      7 * P.s.fee α.vol := by
  have b := (R.trampoline h f hx (b := 0) (by norm_num)).bounce τ m
    (G.stamp 0) (g.read l 0)
  rw [mul_zero, zero_mul,add_zero,add_zero] at b
  change τ.H G x ≤ _ at b
  refine b.trans (add_le_add ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q4 := 3 * (2 * Scale.dust P.s)
                                     let q5 := Scale.fee P.s (Shape.vol α) + q4
                                     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
                                     let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                     let q9 := Cash.Proof.pre (Shape.vol α) 1 Cash.Proof.eps
                                     have q10 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol α)) q8 q10
                                     have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@Shape.vol_nonneg P.g α)
                                     have q13 := Grains.Proof.pos (⟨6, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
                                     let q15 : ℝ := Nat.cast P.s.G
                                     have q16 := @Cash.Rules.div_rule ℝ q7 (Shape.vol α) (q15 ^ 64 :)
                                     have q17 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps :)
                                     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Shape.vol α) _ _ _ 1 q17) (@Eq.refl Bool true)
                                     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Shape.vol α)) (@Cash.Proof.normAtom ℝ q7 ((q15 ^ 64)⁻¹ :)) q18
                                     have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ((Scale.H P.s)⁻¹)) (Eq.trans q16 q19) (@Cash.Proof.aj ℝ _ _ _)
                                     have q21 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                                     have q22 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) q21 rfl
                                     have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q21 rfl
                                     have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 ((Scale.H P.s)⁻¹)) q23
                                     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) q24 q22
                                     let q26 := Scale.dust P.s + Shape.vol α / q15 ^ 64
                                     have q27 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨7, 0, 0⟩) rfl
                                     have q28 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre
                                       (q15 ^ 64)⁻¹ 1 Cash.Proof.eps)) :)
                                     have q29 := Cash.Proof.normAdd q26 q4 _ _ _ q20 q25 (Cash.Proof.left0 _ _ _ _ _ q27 q28)
                                     have q30 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q21 rfl
                                     have q31 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps) :)
                                     have q32 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q31 (@Eq.refl Bool true)
                                     have q33 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre
                                       (q15 ^ 64)⁻¹ 1 Cash.Proof.eps)) :)
                                     have q34 := Cash.Proof.normMul _ q26 _ _ _ (@Cash.Proof.normNat ℝ q7 7) q20 (Cash.Proof.mulR _ _ _ _ _ _ q30 q32 q33)
                                     have q35 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
                                     have q36 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps) :) (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
                                     have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                     have q38 := @Cash.Proof.aLeaf ℝ q7 (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps) :) (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 6, 0⟩) rfl
                                     have q39 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps)) :)
                                     have q40 := Cash.Proof.normSub q5 _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q34 q37) (Cash.Proof.both _ _ _ _ _ _ _ q35 q38 q39)
                                     have q42 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q42
                                     have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q46 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q47 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q45 q46) Grains.Proof.eps_pos
                                     have q48 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Shape.vol α) 1 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps) :)
                                     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) (Cash.Proof.preR q15 _ _ _ 64 q48) (@Eq.refl Bool true)
                                     have q51 := Cash.Proof.preB q15 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                     have q53 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q15 _ (@Cash.Proof.normAtom ℝ _ q15)) q52
                                     have q54 := Cash.Proof.preB q15 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                     have q56 := Cash.Proof.preB q15 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                     have q58 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q53 q55) q57
                                     have q59 := Cash.Proof.preB q15 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                     have q61 := Cash.Proof.preB q15 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                     have q63 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q58 q60) q62
                                     have q64 := Cash.Proof.preB q15 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
                                     have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q15 _ _ _ 64 q17) rfl
                                     have q67 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q15 64 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps)) :) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q68 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q63 q65) (@Cash.Proof.normAtom ℝ q7 ((q15 ^ 64)⁻¹ :)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q66 q67
                                     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsL ℝ q7 q9) rfl
                                     have q70 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (q15 ^ 64)⁻¹ 1 Cash.Proof.eps :)
                                     have q71 := Cash.Proof.preL q15 _ _ _ 64 (Cash.Proof.preR (Shape.vol α) _ _ _ 1 q70)
                                     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q71 (@Eq.refl Bool true)
                                     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q69 q72 (@Cash.Proof.aj ℝ _ _ _)
                                     have q75 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                     have q77 := fun (q1 : ¬q5 ≤ 7 * Scale.fee P.s (Shape.vol α)) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (@Cash.Proof.negLE ℝ _ q5 _ q1) :); have q50 := (Cash.Proof.hmul _ _ _ _ _ q41
                                       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q49 :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q50 (Cash.Proof.heqMul _ _ _ q68 q73) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q76 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                       (Cash.Proof.hmul _ _ _ _ _ q12 q13 q14) q74 q75 :); (Cash.Proof.hfalse q76 :)
                                     exact Classical.byContradiction q77)))
  let B := G + tap f.sym
  have k := f.add_good g m 0
  have i := Live.enlarge_left l {f.root} (tap f.sym)
  have j : (τ.enlarge {f.root}).Live B (D.machine.T f α x) :=
    (R.works.known _ _ _ hx _).trans (.add i (.le Test.snd_le))
  rw [add_right_comm _ (tap x), add_right_comm _ (tap x)]
  have eq : G.stamp 0 + tap f.sym = B.stamp 0 := by simp [B]
  rw [eq]
  exact ((k.H_bid j).free (Live.at_depth i 0) Test.fst_le).cold
    ((k.read j 1).tap (i.trans (.blind (by simp))) 0)

lemma reverse_diff (R : D.Ready) (h : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {G} (g : τ.Good G) (lx : τ.Live G x) (ly : τ.Live G y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (D.machine.T f α x - D.machine.T f α y) +
      7 * P.s.fee α.vol := by
  have t {z} (hz : D.machine.Typed α z) (l : τ.Live G z) :
      (τ.enlarge {f.root}).Live (G + tap f.sym) (D.machine.T f α z) :=
    (R.works.known _ _ _ hz _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  have u := R.typed_sub hx hy
  have v : τ.Live G (x-y) := Live.map₂ lx ly (· - ·)
  exact (R.reverse h u g v m).trans (add_le_add
    ((R.T_sub f hx hy).H (f.add_good g m _) (t u v) (Live.map₂ (t hx lx) (t hy ly) (· - ·))).le le_rfl)

end Ready
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
