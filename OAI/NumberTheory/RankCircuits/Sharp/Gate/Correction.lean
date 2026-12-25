-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Resolution Encoder Stage Real Filter

variable {K : Type} [Field K]

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g : ℝ}

set_option maxHeartbeats 4000000 in
/-- Realize a triform. -/
lemma triform (hf : Fuel z C) (hg : 32 ≤ g)
    {x y t : G.Signal} {a b c : ℝ}
    (hx : Width z a x) (hy : Width z b y) (ht : Width z c t) :
    G.Get g (fun U => ∃ d : G.Signal, Width z (a+b+c+2*C*g) d ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, ∀ p : w.R.Point,
        p.e (w.e d) = w.tri n p (tray x y t)) := by
  have hc := hf.big
  have h {x y a b} := G.selector (x := x) (y := y) (a := a) (b := b) hf (show 32 ≤ g+2 by (set_option backward.isDefEq.respectTransparency false in
                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                           let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                           have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                           have q6 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2)
                                                                                             (@Cash.Proof.ajs ℝ _ _ _)) q7
                                                                                           have q9 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 2, 0⟩) (⟨30, 0, 0⟩) rfl
                                                                                           have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨30, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                                                                           have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) q8 (Cash.Proof.right0 _ _ _ _ _ q9 q10)
                                                                                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                                           have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q13
                                                                                           have q15 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q15
                                                                                           have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                           have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q16 q17
                                                                                           have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hg
                                                                                           have q20 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 30, 0⟩) rfl
                                                                                           have q21 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 30, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                                                                           have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q14 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
                                                                                           have q23 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                                                                                           have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                           have q27 := fun (q1 : ¬32 ≤ g + 2) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                             have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q22 q25 :); (Cash.Proof.hfalse q26 :)
                                                                                           exact Classical.byContradiction q27))
    (d := corner) (by simp only [corner]; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 := rexp (-(g + 2))
                                           let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                           have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q7 rfl
                                           have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q10 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q9 rfl
                                           have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                           have q12 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left0 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
                                           have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨193494, 0, 0⟩) (⟨0, 193494, 0⟩) rfl
                                           have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q16 rfl
                                           have q18 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 193494, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193494, 83332⟩) q18 rfl
                                           have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
                                           have q21 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl) q20 (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q13))
                                           have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
                                           have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q25 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                             ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q24 q21)
                                           have q26 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                           have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q28 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                           have q29 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q27 q28)
                                           have q30 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
                                           have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℝ _ _ _)
                                           have q33 := Cash.L.posScaleD _ _ _ 1 q26 q32 (Cash.L.packD _ _ q29)
                                           have q34 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q33
                                           have q35 := @Cash.Proof.hpos ℝ q4 (⟨4244761115723620994933, 0, 4166649999999⟩) rfl
                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4244761115723620994933, 0, 4166649999999⟩) (⟨4244761115723620994933, 0, 4166649999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4244761115723620994933, 0, 4166649999999⟩) (⟨0, 122477914560214, 83332⟩) q18 rfl
                                           have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                           have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q40 := Cash.Proof.pre g 1 Cash.Proof.eps
                                           have q41 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                           have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q43 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                           have q44 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q46 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                           have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q46
                                           have q48 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                           have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q47 q48
                                           have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 hg
                                           have q51 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                           have q53 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 31⟩ q40)
                                           have q54 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q53) (Cash.L.negD _ _ 5 q45 (Cash.L.packD _ _ q50))
                                           have q55 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q40)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q42 q54)
                                           have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨16, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                           let q58 := Cash.Proof.leaf ⟨1, 0, 1⟩ q40
                                           have q59 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 16, 0⟩ Cash.Proof.eps) q58
                                           have q60 := Cash.Proof.hmul _ _ _ _ _ q55 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59)
                                           have q61 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨4244761115723620994933, 0, 4166649999999⟩) (⟨0, 16, 0⟩) (⟨4244761049057220994933, 0, 4166649999999⟩) rfl
                                           have q62 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4244761049057220994933, 0, 4166649999999⟩ Cash.Proof.eps) q58
                                           let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨4244761049057220994933, 0, 4166649999999⟩ Cash.Proof.eps) q58
                                           have q64 := @Cash.Proof.aj ℝ q4 q63 (Cash.Proof.leaf ⟨0, 122477914560214, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q65 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q61 q62) q64
                                           have q66 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) q60 q65
                                           let q68 := log q3
                                           let q69 := Cash.Proof.pre q68 1 Cash.Proof.eps
                                           let q70 := Cash.Proof.leaf ⟨1, 0, 1⟩ q69
                                           let q71 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q70 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q73 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨25, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q75 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q76 := Cash.L.assemble _ _ _ _ _ _ q6 q6 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q74 q75
                                           have q77 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q78 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q79 := Cash.L.assemble _ _ _ _ _ _ q5 q5 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q77 q78
                                           have q80 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
                                             (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q81 := Cash.L.assemble _ _ _ _ _ _ q76 q79 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl) q73 q80
                                           have q82 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q83 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q85 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q81 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 99⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 0⟩) rfl) q72 q84
                                           have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q87 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                           have q88 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 99⟩) rfl) q86 q87
                                           have q89 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           have q90 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                           have q91 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q92 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q93 := Cash.Proof.invConst _ _ _ (Cash.Proof.powDouble _ _ _ _ q90 q91) q92
                                           have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 1) q93 q86
                                           have q95 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Nat.cast 1) (10 ^ 2)) q94
                                           have q96 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                                           have q97 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.decimalNeg ℝ q4 1 2) q95) q96
                                           have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q97 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q100 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
                                           let q101 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                           have q102 := @Cash.Proof.cLeaf ℝ q4 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q103 := Cash.Proof.both _ _ _ _ _ _ _ q100 q102 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@Cash.Proof.epsR ℝ q4 q101) (@Eq.refl Bool true)
                                           let q105 := Cash.Proof.leaf ⟨0, 100, 0⟩ q101
                                           have q106 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q105
                                           have q108 := @Cash.Proof.cLeaf ℝ q4 q101 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                                           have q109 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q105 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                             ⟨100, 0, 0⟩ q101) Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q108 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q111 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q101) rfl
                                           let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                           have q113 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 99⟩ Cash.Proof.eps) q112
                                           have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q16 rfl
                                           have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q69) (@Eq.refl Bool true)
                                           have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q18 rfl
                                           let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                           have q119 := @Cash.Proof.aj ℝ q4 q118 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q118 (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q121 := Cash.Proof.mulL _ _ _ _ _ _ q115 (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q119) q120
                                           have q123 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 q68)
                                           have q124 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 99⟩ Cash.Proof.eps) q112 (Cash.Proof.leaf ⟨1, 0, 99⟩ Cash.Proof.eps) Cash.Proof.z q112 q100 (@Cash.Proof.azl ℝ q4 q112)
                                           have q125 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q126 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q127 := @Cash.Proof.left1 ℝ _ q118 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q118 q126 (@Cash.Proof.azr ℝ q4 q118)
                                           have q128 := Cash.Proof.both _ _ _ _ _ _ _ q125 q127 (@Cash.Proof.azl ℝ q4 q118)
                                           have q132 := @Cash.Proof.aj ℝ q4 q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q133 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 122477914560214, 83332⟩) (⟨1, 0, 0⟩)
                                             (⟨0, 122477914476881, 83332⟩) rfl
                                           have q134 := Cash.Proof.right1 _ _ _ _ _ q133 (@Cash.Proof.aj ℝ _ q70 _)
                                           have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q70
                                             (Cash.Proof.leaf ⟨0, 122477914476881, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q137 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q139 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q138
                                           have q140 := @Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q141 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                                           have q142 := @Cash.Proof.normNeg ℝ _ q68 q118 q141 (@Cash.Proof.normAtom ℝ q4 q68) q140
                                           let q143 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                           have q144 := Cash.Proof.normSub _ _ _ _ _ q139 q142 (@Cash.Proof.aj ℝ q4 q143 q141)
                                           have q145 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q144 (And.right (Cash.L.Rules.exp (-(g + 2))))
                                           have q146 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q147 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q149 := @Cash.Proof.cLeaf ℝ q4 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q150 := @Cash.Proof.both ℝ _ q143 q141 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)) q118 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q149
                                             (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q69) rfl
                                           have q152 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                           have q154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
                                           let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
                                           have q156 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q152 q153 q154) q151 (@Cash.Proof.aj ℝ q4 q155 q70)
                                           have q157 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q156 (Cash.L.negD _ _ 4 q150 (Cash.L.packD _ _ q145))
                                           have q158 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q155 q70) Cash.Proof.Kind.eq q157
                                           have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q69) rfl
                                           have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                                           let q162 := Cash.Proof.leaf ⟨0, 1, 1⟩ q40
                                           have q163 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q162
                                           let q164 := Cash.Proof.leaf ⟨0, 1, 1⟩ q69
                                           have q165 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q162) q164
                                           have q166 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q160 q161 q163) q159 q165
                                           have q167 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                           have q168 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q169 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q170 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q168 q169)
                                           have q171 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q172 := Cash.Proof.both _ _ _ _ _ _ _ q168 q171 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q173 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
                                           have q175 := Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@Cash.Proof.aj ℝ _ _ _)
                                           have q176 := Cash.L.posScaleD _ _ _ 2 q167 q175 (Cash.L.negD _ _ 1 q172 (Cash.L.packD _ _ q170))
                                           have q177 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q178 := Cash.Proof.both _ _ _ _ _ _ _ q39 q177 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q179 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q178 q176)
                                           have q180 := @Cash.Proof.hpos ℝ q4 (⟨4244761044890570994933, 0, 4166649999999⟩) rfl
                                           have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4244761044890570994933, 0, 4166649999999⟩) (⟨0, 4244761044890570994933, 4166649999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q182 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4244761044890570994933, 0, 4166649999999⟩) (⟨122477914283387, 0, 83332⟩) q18 rfl
                                           have q183 := Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj ℝ _ _ _)
                                           have q184 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 4244761044890570994933, 4166649999999⟩) (⟨0, 4244761049057220994933, 4166649999999⟩) rfl
                                           have q185 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4244761049057220994933, 4166649999999⟩ Cash.Proof.eps) q162
                                           have q186 := @Cash.Proof.aj ℝ q4 q164 (Cash.Proof.leaf ⟨122477914283387, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4244761049057220994933, 4166649999999⟩ Cash.Proof.eps) q162) (Cash.Proof.node q164 (Cash.Proof.leaf
                                             ⟨122477914283387, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                           have q188 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q184 q185) q186 q187
                                           have q189 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q158 q166) (Cash.Proof.hmul _ _ _ _ _ q179 q180 q183) q188
                                           have q190 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨4244761049057220994933, 0, 4166649999999⟩) (⟨0, 4244761049057220994933, 4166649999999⟩) rfl
                                           have q191 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                           have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q193 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q194 := @Cash.Proof.cLeaf ℝ q4 q69 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                           have q195 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 122477914476881, 83332⟩) (⟨122477914283387, 0, 83332⟩)
                                             (⟨0, 193494, 83332⟩) rfl
                                           have q196 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q197 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 193494, 83332⟩
                                             (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                           have q198 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q192 q193) (Cash.Proof.both _ _ _ _ _ _ _ q194 q195 q196) q197
                                           have q201 := fun (q1 : ¬q3 ≤ OfScientific.ofScientific 1 true 2) => have q99 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q98 (Cash.Proof.negLE _ _ _ q1) :);
                                             have q107 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨100, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q72 q104 q106) (Cash.L.negD _ _ 1 q103 (Cash.L.packD _ _ q99)) :);
                                             have q114 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 99⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q113) (Cash.L.negD _ _ _ q109 q107) :); have q130 := (fun
                                             (q67 : Cash.L.D q71 6) => have q122 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q121 q67 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q123 q85 q124 q128 _ _ _ _
                                             (@Cash.L.topD ℝ q4 q112) q88 q114 q122 (@Eq.refl Bool true) :) :); have q131 := (@Cash.L.unpackD ℝ q4 q71 Cash.Proof.Kind.gt (Cash.L.refute _ _ q130) :);
                                             have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q66 q131 (Cash.Proof.both _ _ _ _ _ _ _ q132 q134 q135) :);
                                             have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q136 q189 q198 :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q199 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q200 :)
                                           exact Classical.byContradiction q201))
  refine ((h hx (hy.mul ht)).both
    ((h hy (ht.mul hx)).both (h ht (hx.mul hy)) (c := g+1) (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _)
                                                                  (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _)))
                                                                  (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _))
                                                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q6
                                                                have q10 := fun (q1 : ¬g + 1 + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q8
                                                                  (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                exact Classical.byContradiction q10)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                           have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                           have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                           have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _
                                                                                                             (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ _)
                                                                                                             (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                                             (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _))
                                                                                                             (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                                             (@Cash.Proof.azl ℝ _ _))) q6
                                                                                                           have q10 := fun (q1 : ¬g + 1 + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7
                                                                                                             (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hz ℝ q3)
                                                                                                             (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                                                           exact Classical.byContradiction q10)))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q4 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
         have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _
           (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)))
           (Cash.Proof.both _ _ _ _ _ _ _ q4 q5 q6)
         have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q11 := fun (q1 : ¬g + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 :);
           (Cash.Proof.hfalse q10 :)
         exact Classical.byContradiction q11)) le_rfl).map ?_
  rintro U ⟨⟨s,hs,cs⟩, ⟨u,hu,cu⟩, v,hv,cv⟩
  refine ⟨x*(y*t) - (s+(u+v)), ?_, ?_⟩
  · have w := hu.add (hv.mono (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                   have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                                   have q6 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q6) rfl
                                   have q8 := Cash.Proof.mulR _ _ _ _ _ _ q5 q7 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q8
                                   have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ c _ _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normAdd ℝ _ a b _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ _ b)
                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q9 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                   have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAdd ℝ _ c a _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normAtom ℝ _ a)
                                     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _)) q9 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
                                     (@Cash.Proof.aj ℝ _ _ _))
                                   have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q21 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q11 q20) q20
                                   have q24 := fun (q1 : ¬c + (a + b) + C * (g + 2) ≤ b + (c + a) + C * (g + 2)) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                     have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                   exact Classical.byContradiction q24)))
    have w' := (hs.mono (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                             have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                             have q6 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps)
                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q6) rfl
                             have q8 := Cash.Proof.mulR _ _ _ _ _ _ q5 q7 (@Cash.Proof.ajs ℝ _ _ _)
                             have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q8
                             have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAdd ℝ _ b c _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ c)
                               (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q9 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                               (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAdd ℝ _ c a _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normAtom ℝ _ a)
                               (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _)) q9 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
                               (@Cash.Proof.aj ℝ _ _ _))
                             have q12 := Cash.Proof.normAdd _ _ _ _ _ q11 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                               (@Cash.Proof.aj ℝ _ _ _))
                             have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q16 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q22 := Cash.Proof.both _ _ _ _ _ _ _ q18 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                             have q25 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azr ℝ _ _)) q21 (@Cash.Proof.azr ℝ _ _)) q15 q24
                             have q26 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q12 q23) q25
                             have q28 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q30 := fun (q1 : ¬a + (b + c) + C * (g + 2) ≤ b + (c + a) + C * (g + 2) + 1) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                               have q29 := (Cash.Proof.hadd _ _ _ _ _ q27 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q28 :); (Cash.Proof.hfalse q29 :)
                             exact Classical.byContradiction q30))).add w
    exact (((hx.mul (hy.mul ht)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                           let q6 := Cash.Proof.pre C 1 Cash.Proof.eps
                                           have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q7
                                           have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 hc
                                           have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                           have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 (Cash.Proof.right0 _ _ _ _ _ q4 q10)
                                           have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 0⟩) (⟨17, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨17, 0, 0⟩) rfl) q12
                                           have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                           have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q14
                                           let q16 := Cash.Proof.pre g 1 Cash.Proof.eps
                                           have q17 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                           have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q15 q17
                                           have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hg
                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 1⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q16) rfl
                                           have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 16, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q16)
                                           have q23 := Cash.Proof.hmul _ _ _ _ _ q19 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q20 q21 q22)
                                           have q24 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨17, 0, 0⟩) (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q25 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q16)
                                           have q26 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q13 q23 (Cash.Proof.right0 _ _ _ _ _ q24 q25)
                                           have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                           have q28 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q16)
                                           have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q28 rfl
                                           have q30 := Cash.Proof.mulR _ _ _ _ _ _ q27 q29 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q31 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q26 q30
                                           have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAdd ℝ _ c a _ _ _ (@Cash.Proof.normAtom ℝ _ c) (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.ajs ℝ _ _ _))
                                             (@Cash.Proof.ajs ℝ _ _ _)
                                           have q33 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                           have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.normNat ℝ q3 2) q33
                                           have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                           have q37 := Cash.Proof.mulR _ _ _ _ _ _ q35 q36 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q34 q37
                                           have q39 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                           let q40 := Cash.Proof.pre C 1 q16
                                           have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
                                           let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                           let q43 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
                                           have q44 := Cash.Proof.left1 _ _ _ _ _ q41 (@Cash.Proof.aj ℝ q3 q42 q43)
                                           let q45 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                           have q46 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q42 q43) q45
                                           have q47 := Cash.Proof.normAdd _ _ _ _ _ q32 q38 (Cash.Proof.both _ _ _ _ _ _ _ q44 q39 q46)
                                           have q48 := Cash.Proof.normAdd _ _ _ _ _ q47 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.left0 ℝ _ _ q45 _ _ _ (@Cash.Proof.left0 ℝ _ q42 q43 _ _ _ (@Cash.Proof.ajs ℝ _ q42 _)
                                             (@Cash.Proof.aj ℝ _ _ q43)) (@Cash.Proof.aj ℝ _ _ q45))
                                           have q49 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q50 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q42
                                           let q51 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q42
                                           have q52 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q49 q50) (@Cash.Proof.aj ℝ q3 q51 q43)
                                           have q53 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q51 q43) q45
                                           have q54 := Cash.Proof.normAdd _ _ _ _ _ q48 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q52 q53)
                                           have q55 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q56 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q58 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q59 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q60 := Cash.Proof.both _ _ _ _ _ _ _ q58 q59 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q61 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q62 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q64 := Cash.Proof.both _ _ _ _ _ _ _ q60 q63 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q65 := Cash.Proof.both _ _ _ _ _ _ _ q64 q57 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q66 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                           have q67 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                           let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                           have q69 := Cash.Proof.right0 _ _ _ _ _ q61 (@Cash.Proof.azl ℝ q3 q68)
                                           have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q68
                                           have q71 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q59 q67) q69 q70
                                           have q72 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q68) (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                           have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 (Cash.Proof.right0 _ _ _ _ _ q55 q66) q72
                                           have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAdd ℝ _ b c _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ c)
                                             (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.normNeg _ _ _ q54 q65) q73
                                           have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                           have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
                                           have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
                                           have q80 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q40)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                           have q84 := fun (q1 : ¬a + (b + c) ≤ b + (c + a) + C * (g + 2) + 1 + 1) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                             have q81 := (Cash.Proof.hmul _ _ _ _ _ q75 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q79 q76 q80) :); have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                             (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q81 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q4 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                             have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q82 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)
                                             (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q83 :)
                                           exact Classical.byContradiction q84))).sub w').mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                    have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                                                                                    let q6 := Cash.Proof.pre C 1 Cash.Proof.eps
                                                                                                    let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                                    have q8 := @Cash.Proof.ajs ℝ q3 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                    have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q8
                                                                                                    have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 hc
                                                                                                    have q11 := Cash.Proof.right0 _ _ _ _ _ q4 (@Cash.Proof.azl ℝ q3 q7)
                                                                                                    have q12 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q10 q11
                                                                                                    have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                    have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q13
                                                                                                    let q15 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                                                    have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                    have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q14 q16
                                                                                                    have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hg
                                                                                                    have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q3 q15) rfl
                                                                                                    have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q15)
                                                                                                    have q22 := Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21)
                                                                                                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                    have q24 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q15)
                                                                                                    have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q24 rfl
                                                                                                    have q26 := Cash.Proof.mulR _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                    have q27 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q12 q22 q26
                                                                                                    have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨27, 0, 31⟩) (⟨27, 0, 31⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q29 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨27, 0, 31⟩) rfl) q28
                                                                                                    have q30 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAdd ℝ _ c a _ _ _ (@Cash.Proof.normAtom ℝ _ c)
                                                                                                      (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                      (@Cash.Proof.aj ℝ _ _ _))
                                                                                                    have q31 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                                                    have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 g) (@Cash.Proof.normNat ℝ q3 2) q31
                                                                                                    have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                    have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                                    have q35 := Cash.Proof.mulR _ _ _ _ _ _ q33 q34 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                    have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q32 q35
                                                                                                    let q37 := Cash.Proof.leaf ⟨2, 0, 0⟩ q6
                                                                                                    have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q37
                                                                                                    let q39 := Cash.Proof.pre C 1 q15
                                                                                                    have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                                                                                    let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)
                                                                                                    let q42 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                                                                                    have q43 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q3 q41 q42)
                                                                                                    let q44 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q37
                                                                                                    have q45 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q41 q42) q44
                                                                                                    have q46 := Cash.Proof.normAdd _ _ _ _ _ q30 q36 (Cash.Proof.both _ _ _ _ _ _ _ q43 q38 q45)
                                                                                                    have q47 := Cash.Proof.normAdd _ _ _ _ _ q46 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.left0 ℝ _ _ q44 _ _ _
                                                                                                      (@Cash.Proof.left0 ℝ _ q41 q42 _ _ _ (@Cash.Proof.ajs ℝ _ q41 _) (@Cash.Proof.aj ℝ _ _ q42)) (@Cash.Proof.aj ℝ _ _ q44))
                                                                                                    have q48 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                    have q49 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                    let q50 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                    have q51 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q48 q49) (@Cash.Proof.aj ℝ q3 q50 q42)
                                                                                                    have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q50 q42) q44
                                                                                                    have q53 := Cash.Proof.normAdd _ _ _ _ _ q47 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q51 q52)
                                                                                                    have q54 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                                    have q55 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                    let q56 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q41
                                                                                                    have q57 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q54 q55) (@Cash.Proof.aj ℝ q3 q56 q42)
                                                                                                    have q58 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q56 q42) q44
                                                                                                    have q59 := Cash.Proof.normAdd _ _ _ _ _ q53 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q57 q58)
                                                                                                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                                                                                    have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 C) q60
                                                                                                    have q62 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q24 rfl
                                                                                                    have q63 := Cash.Proof.normMul _ _ _ _ _ q61 (@Cash.Proof.normAtom ℝ q3 g) q62
                                                                                                    have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ c _ q41 _ (@Cash.Proof.normAdd ℝ _ a b _ _ _
                                                                                                      (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ _ c)
                                                                                                      (@Cash.Proof.left0 ℝ _ _ _ q41 _ _ (@Cash.Proof.ajs ℝ _ _ q41) (@Cash.Proof.aj ℝ _ _ _))) q63 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                      (@Cash.Proof.left1 ℝ _ q41 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q41 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                                    have q65 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q66 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q67 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q68 := @Cash.Proof.cLeaf ℝ q3 q39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                    have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                    have q70 := Cash.Proof.both _ _ _ _ _ _ _ q66 q69 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                    have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q65 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                    have q72 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl ℝ q3 q37)
                                                                                                    have q73 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                                                                    have q74 := @Cash.Proof.aLeaf ℝ q3 q39 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q75 := Cash.Proof.both _ _ _ _ _ _ _ q67 q74 (@Cash.Proof.azl ℝ _ _)
                                                                                                    have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                                                                                    have q77 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q66 q73) q75 q76
                                                                                                    have q78 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)) q37
                                                                                                    have q79 := Cash.Proof.normSub _ _ _ _ _ q59 (Cash.Proof.normNeg _ _ _ q64 q71) (Cash.Proof.both _ _ _ _ _ _ _ q77 q72 q78)
                                                                                                    have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                    have q82 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 31⟩) (⟨3, 0, 31⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q3 q39) rfl
                                                                                                    have q84 := Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                    let q85 := Cash.Proof.leaf ⟨0, 1, 31⟩ q39
                                                                                                    let q86 := Cash.Proof.leaf ⟨1, 0, 15⟩ q6
                                                                                                    have q87 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 31⟩ Cash.Proof.eps) q85) q86
                                                                                                    have q89 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨27, 0, 31⟩) (⟨3, 0, 31⟩) (⟨15, 0, 15⟩) rfl
                                                                                                    have q90 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨15, 0, 15⟩ Cash.Proof.eps) q85
                                                                                                    let q91 := Cash.Proof.node (Cash.Proof.leaf ⟨15, 0, 15⟩ Cash.Proof.eps) q85
                                                                                                    have q92 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨3, 0, 31⟩ Cash.Proof.eps) q85 (Cash.Proof.leaf ⟨27, 0, 31⟩ Cash.Proof.eps)
                                                                                                      (Cash.Proof.leaf ⟨15, 0, 15⟩ Cash.Proof.eps) q91 q89 q90
                                                                                                    have q93 := Cash.Proof.right0 _ _ _ _ _ q92 (@Cash.Proof.aj ℝ q3 q91 q86)
                                                                                                    have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨15, 0, 15⟩) (⟨0, 15, 15⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                    have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 15⟩) (⟨15, 0, 15⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                                                                                    have q97 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 15, 15⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨15, 0, 15⟩ q6)
                                                                                                    have q98 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q3 (⟨15, 0, 15⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97)
                                                                                                    have q99 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨15, 0, 15⟩) (⟨0, 15, 15⟩) rfl
                                                                                                    have q100 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨15, 0, 15⟩ Cash.Proof.eps) q85 (Cash.Proof.leaf
                                                                                                      ⟨0, 15, 15⟩ Cash.Proof.eps) Cash.Proof.z q85 q99 (@Cash.Proof.azl ℝ q3 q85)
                                                                                                    have q101 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 15⟩) (⟨15, 0, 15⟩) (⟨1, 0, 0⟩) rfl
                                                                                                    have q102 := @Cash.Proof.both ℝ _ q91 q86 (Cash.Proof.leaf ⟨0, 15, 15⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨15, 0, 15⟩ q6) q85 q7
                                                                                                      (Cash.Proof.node q85 q7) q100 q101 (@Cash.Proof.aj ℝ q3 q85 q7)
                                                                                                    have q105 := fun (q1 : ¬b + (c + a) + C * (g + 2) + 1 + 1 + 1 ≤ a + b + c + 2 * C * g) =>
                                                                                                      have q80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q79 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q88 := (Cash.Proof.hmul _ _ _ _ _ q80
                                                                                                      (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q84 q81 q87) :);
                                                                                                      have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q29 q88 q93 :);
                                                                                                      have q103 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q94 q98 q102 :);
                                                                                                      have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q103 (@Cash.Proof.both ℝ _ _ _ q85 q7 _ _ _
                                                                                                      (@Cash.Proof.cLeaf ℝ _ q39 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q104 :)
                                                                                                    exact Classical.byContradiction q105))
  intro w hw
  filter_upwards [cs w hw,cu w hw,cv w hw] with n e f k
  intro p
  simp only [map_sub,map_add,map_mul,e p,f p,k p, Watch.tri_tray,
    tri, tray0, tray1, tray2]

/-- Realize the difference of two triforms with a width saving. -/
lemma triform_diff (hf : Fuel z C) (hg : 32 ≤ g)
    {X Y : Trio G.Signal} {a : Trio ℝ} {s : ℝ}
    (hx : ∀ j, Width z (a j) (X j)) (hy : ∀ j, Width z (a j) (Y j))
    (hs : ∀ j, Width z (a j - s) (X j - Y j)) :
    G.Get g (fun U => ∃ d : G.Signal, Width z (a.total - s + 4*C*g) d ∧
      ∀ w ∈ U, ∀ᶠ n in atTop, ∀ p : w.R.Point,
        p.e (w.e d) = w.tri n p X - w.tri n p Y) := by
  have hc := hf.big
  have h : 32 ≤ g+2 := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q6 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q7
                           have q9 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 2, 0⟩) (⟨30, 0, 0⟩) rfl
                           have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨30, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                           have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) q8 (Cash.Proof.right0 _ _ _ _ _ q9 q10)
                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                           have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q13
                           have q15 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                           have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q15
                           have q17 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                           have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q16 q17
                           have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hg
                           have q20 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 30, 0⟩) rfl
                           have q21 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 30, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                           have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q14 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
                           have q23 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                           have q24 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                           have q27 := fun (q1 : ¬32 ≤ g + 2) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q22 q25 :);
                             (Cash.Proof.hfalse q26 :)
                           exact Classical.byContradiction q27)
  refine (((G.triform hf h (hs 0) (hx 1) (hx 2)).both
    (G.triform hf h (hy 0) (hs 1) (hx 2)) (c := g+1) (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _)
                                                            (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                            (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q6
                                                          have q10 := fun (q1 : ¬g + 1 + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q9 := (Cash.Proof.hadd _ _ _ _ _ q8
                                                            (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                          exact Classical.byContradiction q10)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                     have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                     have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                     have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g)
                                                                                                       (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                       (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _
                                                                                                       (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) q6
                                                                                                     have q10 := fun (q1 : ¬g + 1 + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                       have q9 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q9 :)
                                                                                                     exact Classical.byContradiction q10))).both
    (G.triform hf h (hy 0) (hy 1) (hs 2)) le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q4 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _))
                                                        (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _))
                                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) (Cash.Proof.both _ _ _ _ _ _ _ q4 q5 q6)
                                                      have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q11 := fun (q1 : ¬g + 1 ≤ g + 2) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8
                                                        (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                                                      exact Classical.byContradiction q11))).map ?_

  rintro U ⟨⟨⟨x,hx',f⟩,y,hy',k⟩,t,ht,c⟩
  refine ⟨x+y+t,
    ((hx'.add (hy'.mono (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instNeZeroSucc 2
                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q5 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                               (nat_lit 0))))
                             have q6 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                               (nat_lit 1))))
                             have q7 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q7
                             have q9 := Cash.Proof.normSub _ _ _ _ _ q6 q8 (@Cash.Proof.aj ℝ _ _ _)
                             let q10 := @Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)
                               (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q4))
                             let q11 := @Cash.Proof.node Real q4 (@Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                               (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q4)))
                               (@Cash.Proof.leaf Real q4 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (@Cash.Proof.pre Real q4 s (nat_lit 1) (@Cash.Proof.eps Real q4)))
                             have q12 := Cash.Proof.normAdd _ _ _ _ _ q5 q9 (@Cash.Proof.ajs ℝ q4 q10 q11)
                             have q13 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                               (nat_lit 2))))
                             have q14 := Cash.Proof.normAdd _ _ _ _ _ q12 q13 (@Cash.Proof.left1 ℝ _ q11 q10 _ _ _ (@Cash.Proof.aj ℝ _ q10 _) (@Cash.Proof.aj ℝ _ q11 _))
                             let q15 := Cash.Proof.pre C 1 Cash.Proof.eps
                             have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q15) rfl
                             have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 C) q16
                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q15) rfl
                             have q19 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps)
                             have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q19) rfl
                             have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ _ _ _)
                             have q22 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.ajs ℝ _ _ _)) q21
                             let q23 := @Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                               (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q4)
                             have q24 := @Cash.Proof.aj ℝ q4 (@Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23) (Cash.Proof.leaf ⟨4, 0, 0⟩ q15)
                             let q25 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23) (Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q15)
                             have q26 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.aj ℝ q4 q10 q25)
                             let q27 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)
                             let q28 := Cash.Proof.node q10 q25
                             have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) q28
                             have q30 := @Cash.Proof.aj ℝ q4 q11 (@Cash.Proof.node Real q4 (@Cash.Proof.leaf Real q4 { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q27) q28)
                             have q31 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q26 q29) q30
                             have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ s q10 _ _ q5 q8 (@Cash.Proof.ajs ℝ _ q10 _)) q6 (@Cash.Proof.left0 ℝ _ _ q10 _ q11 _
                               (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q11 q10))) q13 (@Cash.Proof.left1 ℝ _ q11 q10 _ _ _ (@Cash.Proof.aj ℝ _ q10 _) (@Cash.Proof.aj ℝ _ q11 _))
                             have q33 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q34 := @Cash.Proof.cLeaf ℝ q4 (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                               (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q35 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q36 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q34 q37 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q39 := Cash.Proof.both _ _ _ _ _ _ _ q33 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q40 := @Cash.Proof.cLeaf ℝ q4 (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
                               (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q44 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q32 q22 q31) q43
                             have q45 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q14 q22 q31) q44 q43
                             have q48 := fun (q1 : Not (@LE.le Real instLE (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (a
                               (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (@HSub.hSub Real Real Real
                               (@instHSub Real instSub) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                               (nat_lit 1)))) s)) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))))
                               (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)) C)
                               (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3))))) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd)
                               (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HSub.hSub Real Real Real (@instHSub Real instSub) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                               (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) s) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                               (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                               (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HMul.hMul Real Real Real (@instHMul Real instMul)
                               (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)) C) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
                               (nat_lit 2) instNatCast q3))))))) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz ℝ q4)
                               (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
                             exact Classical.byContradiction q48)))).add (ht.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q2 := @Nat.instNeZeroSucc 2
                                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                       have q5 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                                                                                       have q6 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                                                                                       have q7 := Cash.Proof.normAdd _ _ _ _ _ q5 q6 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                       have q8 := @Cash.Proof.normAtom ℝ q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                                                                                       have q9 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 s) q9
                                                                                       have q11 := Cash.Proof.normSub _ _ _ _ _ q8 q10 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                       let q12 := @Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q4)
                                                                                       have q13 := @Cash.Proof.aj ℝ q4 (@Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                         (Cash.Proof.pre s 1 Cash.Proof.eps))
                                                                                       let q14 := @Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                                                                                         (nat_lit 1) (@Cash.Proof.eps Real q4))
                                                                                       let q15 := @Cash.Proof.leaf Real q4 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                                                                                         (nat_lit 1) (@Cash.Proof.eps Real q4))
                                                                                       let q16 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12)
                                                                                         (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (Cash.Proof.pre s (nat_lit 1) Cash.Proof.eps))
                                                                                       have q17 := @Cash.Proof.aj ℝ q4 q16 (@Cash.Proof.node Real q4 q14 q15)
                                                                                       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q13 (@Cash.Proof.aj ℝ q4 q14 q15) q17
                                                                                       let q19 := Cash.Proof.pre C 1 Cash.Proof.eps
                                                                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q19) rfl
                                                                                       have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 C) q20
                                                                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q19) rfl
                                                                                       have q23 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q23) rfl
                                                                                       have q25 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                       have q26 := Cash.Proof.normMul _ _ _ _ _ q21 (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNat ℝ q4 2)
                                                                                         (@Cash.Proof.ajs ℝ _ _ _)) q25
                                                                                       have q27 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨4, 0, 0⟩ q19)
                                                                                       let q28 := Cash.Proof.node q15 (Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q19)
                                                                                       have q29 := Cash.Proof.left1 _ _ _ _ _ q27 (@Cash.Proof.aj ℝ q4 q14 q28)
                                                                                       let q30 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 Cash.Proof.eps)
                                                                                       let q31 := Cash.Proof.node q14 q28
                                                                                       have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q30) q31
                                                                                       have q33 := @Cash.Proof.aj ℝ q4 q16 (@Cash.Proof.node Real q4 (@Cash.Proof.leaf Real q4 { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q30) q31)
                                                                                       have q34 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q29 q32) q33
                                                                                       have q35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ q4 _ _ _ _ _ q7 q11 q18) q26 q34
                                                                                       have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ s q14 _ _ q5 q10 (@Cash.Proof.ajs ℝ _ q14 _)) q6
                                                                                         (@Cash.Proof.left0 ℝ _ _ q14 _ q16 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q16 q14))) q8 (@Cash.Proof.left1 ℝ _ q16 q14 q15 _ _
                                                                                         (@Cash.Proof.aj ℝ q4 q14 q15) q17)
                                                                                       have q37 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q36 q26 q34) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.left0 ℝ _ q16 _ _ _ _
                                                                                         (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                       have q38 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                       have q39 := @Cash.Proof.cLeaf ℝ q4 (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)
                                                                                         (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q4)) (⟨1, 0, 0⟩)
                                                                                         (⟨0, 1, 0⟩) rfl
                                                                                       have q40 := @Cash.Proof.cLeaf ℝ q4 (@Cash.Proof.pre Real q4 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                                         (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q4)) (⟨1, 0, 0⟩)
                                                                                         (⟨0, 1, 0⟩) rfl
                                                                                       have q41 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                       have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q44 := Cash.Proof.both _ _ _ _ _ _ _ q38 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q45 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                       have q46 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q47 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q49 := Cash.Proof.both _ _ _ _ _ _ _ q48 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q49 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                       have q51 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                       have q52 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q47 (@Cash.Proof.azr ℝ _ _)) q45
                                                                                         (@Cash.Proof.azr ℝ _ _)) q44 q51
                                                                                       have q53 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q37 q50) q52
                                                                                       have q55 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                       have q57 := fun (q1 : Not (@LE.le Real instLE (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd)
                                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)
                                                                                         (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                                         (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))))
                                                                                         (@HSub.hSub Real Real Real (@instHSub Real instSub) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                                         (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) s)) (@HMul.hMul Real Real Real (@instHMul Real instMul)
                                                                                         (@HMul.hMul Real Real Real (@instHMul Real instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)) C)
                                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)))))
                                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real
                                                                                         (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HSub.hSub Real Real Real (@instHSub Real instSub) (a (@OfNat.ofNat (Fin
                                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                                                                         (nat_lit 0)))) s) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)
                                                                                         (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))) (@HMul.hMul Real Real Real (@instHMul Real instMul)
                                                                                         (@HMul.hMul Real Real Real (@instHMul Real instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)) C)
                                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)))))
                                                                                         (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))))) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53
                                                                                         (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q54 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q55 :); (Cash.Proof.hfalse q56 :)
                                                                                       exact Classical.byContradiction q57)))).mono (by 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.instNeZeroSucc 2
                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ q2
                                                                       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                       have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q6
                                                                       let q8 := Cash.Proof.pre C 1 Cash.Proof.eps
                                                                       let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                       have q10 := @Cash.Proof.ajs ℝ q5 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q7 q10
                                                                       have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 hc
                                                                       have q13 := Cash.Proof.right0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q5 q9)
                                                                       have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q12 q13
                                                                       have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                       have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q15
                                                                       let q17 := Cash.Proof.pre g 1 Cash.Proof.eps
                                                                       have q18 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) q16 q18
                                                                       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 hg
                                                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
                                                                       have q23 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q17)
                                                                       have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                                                                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                                       have q26 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q17)
                                                                       have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q26 rfl
                                                                       have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q14 q24 q28
                                                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29, 0, 31⟩) (⟨29, 0, 31⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                       have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨29, 0, 31⟩) rfl) q30
                                                                       have q32 := @Cash.Proof.normAtom ℝ q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))
                                                                       have q33 := @Cash.Proof.normAtom ℝ q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))
                                                                       have q34 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 s) q34
                                                                       have q36 := Cash.Proof.normSub _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q37 := @Cash.Proof.leaf Real q5 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                         (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (nat_lit 1)
                                                                         (@Cash.Proof.eps Real q5))
                                                                       let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)
                                                                       let q39 := Cash.Proof.node q37 q38
                                                                       let q40 := @Cash.Proof.leaf Real q5 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                         (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (nat_lit 1)
                                                                         (@Cash.Proof.eps Real q5))
                                                                       have q41 := Cash.Proof.normAdd _ _ _ _ _ q36 q32 (@Cash.Proof.ajs ℝ q5 q39 q40)
                                                                       have q42 := @Cash.Proof.normAtom ℝ q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                         (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                                                       have q43 := Cash.Proof.normAdd _ _ _ _ _ q41 q42 (@Cash.Proof.left0 ℝ _ q40 q39 _ _ _ (@Cash.Proof.ajs ℝ _ q40 _) (@Cash.Proof.aj ℝ _ _ q39))
                                                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                                                                       have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C) q44
                                                                       have q46 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                       have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 g) (@Cash.Proof.normNat ℝ q5 2) q46
                                                                       have q48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                                       have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
                                                                       have q50 := Cash.Proof.mulR _ _ _ _ _ _ q48 q49 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       let q51 := Cash.Proof.leaf ⟨4, 0, 0⟩ q8
                                                                       let q52 := Cash.Proof.node q38 q51
                                                                       have q53 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q38 q51) (@Cash.Proof.aj ℝ q5 q37 q52)
                                                                       let q54 := Cash.Proof.pre C 1 q17
                                                                       let q55 := Cash.Proof.node q37 q52
                                                                       have q56 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q54) q55
                                                                       let q57 := @Cash.Proof.leaf Real q5 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                         (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))) (nat_lit 1)
                                                                         (@Cash.Proof.eps Real q5))
                                                                       let q58 := Cash.Proof.node q57 q40
                                                                       let q59 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q54) q55
                                                                       have q60 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q53 q56) (@Cash.Proof.aj ℝ q5 q58 q59)
                                                                       have q61 := Cash.Proof.normAdd _ _ _ _ _ q43 (Cash.Proof.normMul _ _ _ _ _ q45 q47 q50) q60
                                                                       have q62 := Cash.Proof.normAdd _ _ _ _ _ q61 (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.left0 ℝ _ q58 q59 _ _ _ (@Cash.Proof.left0 ℝ _ q57 q40 _ _ _
                                                                         (@Cash.Proof.ajs ℝ _ q57 _) (@Cash.Proof.aj ℝ _ _ q40)) (@Cash.Proof.aj ℝ _ _ q59))
                                                                       have q63 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q57
                                                                       let q65 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q57
                                                                       have q66 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q57 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps) q65 q63 q64
                                                                       have q67 := Cash.Proof.left0 _ _ _ _ _ q66 (@Cash.Proof.aj ℝ q5 q65 q40)
                                                                       have q68 := @Cash.Proof.aj ℝ q5 (@Cash.Proof.node Real q5 q65 q40) q59
                                                                       have q69 := Cash.Proof.normAdd _ _ _ _ _ q62 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q67 q68)
                                                                       have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q37 q58 _ q33 (@Cash.Proof.normAdd ℝ _ _ _ q40 q57 q58 q32 q42 (@Cash.Proof.ajs ℝ _ q40 q57))
                                                                         (@Cash.Proof.ajs ℝ _ q37 q58)) q35 (@Cash.Proof.left1 ℝ _ q58 q37 q38 q39 _ (@Cash.Proof.aj ℝ _ q37 q38) (@Cash.Proof.aj ℝ _ q58 q39))
                                                                       have q71 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                                                                       have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 C) q71
                                                                       have q73 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q26 rfl
                                                                       have q74 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q5 g) q73
                                                                       have q75 := @Cash.Proof.ajs ℝ q5 q39 (Cash.Proof.leaf ⟨4, 0, 0⟩ q54)
                                                                       have q76 := @Cash.Proof.aj ℝ q5 q58 (@Cash.Proof.node Real q5 (@Cash.Proof.leaf Real q5 { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q54) q39)
                                                                       have q77 := Cash.Proof.normAdd (Trio.total a - s) _ _ _ _ q70 q74 (Cash.Proof.left1 _ _ _ _ _ q75 q76)
                                                                       have q78 := @Cash.Proof.cLeaf ℝ q5 (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q79 := @Cash.Proof.cLeaf ℝ q5 (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                       have q81 := @Cash.Proof.cLeaf ℝ q5 q54 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                       have q82 := @Cash.Proof.cLeaf ℝ q5 (@Cash.Proof.pre Real q5 (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q83 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q84 := Cash.Proof.both _ _ _ _ _ _ _ q82 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                       have q85 := Cash.Proof.both _ _ _ _ _ _ _ q81 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                       have q86 := Cash.Proof.both _ _ _ _ _ _ _ q80 q85 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                       have q87 := @Cash.Proof.aLeaf ℝ q5 q54 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                       have q88 := Cash.Proof.left0 _ _ _ _ _ q83 (@Cash.Proof.azl ℝ q5 q51)
                                                                       have q89 := Cash.Proof.both _ _ _ _ _ _ _ q82 q88 (@Cash.Proof.azl ℝ q5 q51)
                                                                       have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q54) q51
                                                                       have q91 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                       have q92 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q57 _ _ _ q78 (@Cash.Proof.azr ℝ _ _)) q79 q91
                                                                       have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q54) q51)
                                                                       have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 (Cash.Proof.both _ _ _ _ _ _ _ q87 q89 q90) q93
                                                                       have q95 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q77 q86) q94
                                                                       have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 63⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                       have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 63⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q5 q54) rfl
                                                                       have q99 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 63⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                                       have q100 := Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q101 := Cash.Proof.leaf ⟨0, 1, 31⟩ q54
                                                                       have q102 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 31⟩ Cash.Proof.eps) (Cash.Proof.node q101 (Cash.Proof.leaf ⟨1, 0, 15⟩ q8))
                                                                       have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨15, 0, 15⟩) (⟨0, 15, 15⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                       have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15, 0, 15⟩) (⟨15, 0, 15⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                                       have q106 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 15, 15⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨15, 0, 15⟩ q8)
                                                                       have q107 := Cash.Proof.hmul _ _ _ _ _ q12 (@Cash.Proof.hpos ℝ q5 (⟨15, 0, 15⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q104 q105 q106)
                                                                       have q108 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 31⟩) (⟨0, 15, 15⟩) (⟨0, 29, 31⟩) rfl
                                                                       have q109 := @Cash.Proof.aLeaf ℝ q5 q8 (⟨1, 0, 15⟩) (⟨15, 0, 15⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q110 := @Cash.Proof.left1 ℝ _ q101 (Cash.Proof.leaf ⟨1, 0, 15⟩ q8) (Cash.Proof.leaf ⟨15, 0, 15⟩ q8) q9 (Cash.Proof.node q101 q9) q109 (@Cash.Proof.aj ℝ q5 q101 q9)
                                                                       have q111 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 29, 31⟩ Cash.Proof.eps) (Cash.Proof.node q101 q9)
                                                                       have q115 := fun (q1 : Not (@LE.le Real instLE (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd)
                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd)
                                                                         (@HSub.hSub Real Real Real (@instHSub Real instSub) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                         (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) s) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                                                         (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))) (a (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                                                         (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))) (@HMul.hMul Real Real Real
                                                                         (@instHMul Real instMul) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3)) C)
                                                                         (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd) g (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast q3))))) (@OfNat.ofNat Real
                                                                         (nat_lit 1) (@One.toOfNat1 Real instOne))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne))) (@HAdd.hAdd Real Real Real (@instHAdd Real instAdd)
                                                                         (@HSub.hSub Real Real Real (@instHSub Real instSub) (@Trio.total Real instAdd a) s) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HMul.hMul Real Real Real
                                                                         (@instHMul Real instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) instNatCast q4)) C) g)))) =>
                                                                         have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q103 := (Cash.Proof.hmul _ _ _ _ _ q96 (@Cash.Proof.hpos ℝ q5
                                                                         (⟨1, 0, 63⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q97 q100 q102) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q103 q107
                                                                         (Cash.Proof.both _ _ _ _ _ _ _ q108 q110 q111) :); have q113 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q112 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q29 q113
                                                                         (@Cash.Proof.both ℝ _ _ _ q101 q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q54 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
                                                                         (Cash.Proof.hfalse q114 :)
                                                                       exact Classical.byContradiction q115)),
    ?_⟩
  intro w hw
  filter_upwards [f w hw,k w hw,c w hw] with n e d l
  intro p
  simp only [map_add,e p,d p,l p,Watch.tri_tray,map_sub]
  exact (tri.diff n p (w.triple X) (w.triple Y)).symm

lemma read6 (hf : Fuel z C) (hg : 32 ≤ g)
    {x : G.Signal} {a : ℝ}
    (hx : Width z a x) {u : Cuts} (hu : u.length = 6) :
    G.Get g (fun U =>
      ∃ y : G.Signal, Width z (a+10*C*g) y ∧ (x = 0 → y = 0) ∧
        ∀ w ∈ U, w.Reads u x y) := by
  by_cases e : x = 0
  · rw [e]
    refine Get.pure (fun _ => ⟨0,.zero,id,?_⟩)
    intro w _ p; rw [map_zero,map_zero,map_zero]
  refine (G.read hf hg hx u).map ?_
  rintro _ ⟨y,hy,h⟩
  exact ⟨y,hy.mono (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _ _
                        let q2 : ℝ := Nat.cast (Cuts.length u)
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q5
                        let q7 := Cash.Proof.pre C 1 Cash.Proof.eps
                        let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                        have q9 := @Cash.Proof.ajs ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) q6 q9
                        have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Fuel.big hf)
                        have q12 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q4 q8)
                        have q13 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q11 q12
                        have q14 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                        have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q14
                        let q16 := Cash.Proof.pre g 1 Cash.Proof.eps
                        let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                        have q18 := @Cash.Proof.ajs ℝ q4 q17 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 g) q15 q18
                        have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 hg
                        have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                        have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q16)
                        have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                        have q26 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
                        have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q26 rfl
                        have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
                        have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q13 q24 q28
                        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨559, 0, 143⟩) (⟨559, 0, 143⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨559, 0, 143⟩) rfl) q30
                        have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨43, 0, 287⟩) (⟨0, 43, 8⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43, 0, 287⟩) (⟨43, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                        have q34 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 43, 8⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨43, 0, 287⟩ q16)
                        have q35 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q4 (⟨43, 0, 287⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34)
                        have q36 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨559, 0, 143⟩) (⟨0, 43, 8⟩) (⟨0, 43, 47⟩) rfl
                        have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 43, 47⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨43, 0, 287⟩ q16)
                        have q38 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q35 (Cash.Proof.right0 _ _ _ _ _ q36 q37)
                        have q39 := @Cash.Proof.sendCmp ℝ q4 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq (Cuts.length u) 6 hu
                        let q40 := Cash.Proof.pre q2 1 Cash.Proof.eps
                        have q41 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q41
                        have q43 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                        have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 6) q42 q43
                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                        have q47 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj ℝ _ _ _)
                        have q48 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q44 q39) q47
                        let q49 := Cash.Proof.pre C 1 q16
                        have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q49) rfl
                        have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) (⟨0, 9, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                        have q52 := Cash.Proof.mulR _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
                        let q53 := Cash.Proof.pre C 1 q40
                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q53) (@Eq.refl Bool true)
                        let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                        let q56 := Cash.Proof.node q55 (Cash.Proof.leaf ⟨0, 9, 0⟩ q7)
                        let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
                        have q58 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj ℝ q4 q56 q57)
                        have q59 := Cash.Proof.preR C _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q40)
                        have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨0, 9, 0⟩) (⟨3, 0, 1⟩) q59 rfl
                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (@Cash.Proof.preR ℝ _ C q40 q16 _ 1 (@Cash.Proof.preR ℝ _ g q40 _ q40 1 (@Cash.Proof.epsR ℝ q4 q40))) rfl
                        let q62 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 q40)
                        let q63 := Cash.Proof.leaf ⟨0, 1, 5⟩ q62
                        let q64 := Cash.Proof.leaf ⟨3, 0, 1⟩ q53
                        have q65 := Cash.Proof.mulR _ _ _ _ _ _ q61 q60 (@Cash.Proof.aj ℝ q4 q63 q64)
                        have q66 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (Cash.Proof.preR C _ _ _ 1 q66) rfl
                        let q68 := Cash.Proof.pre C 1 (Cash.Proof.pre q2 2 Cash.Proof.eps)
                        let q69 := Cash.Proof.leaf ⟨0, 1, 5⟩ q68
                        have q70 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q63 q64) q69
                        have q71 := @Cash.Proof.aLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨5, 0, 1⟩) rfl
                        let q72 := Cash.Proof.leaf ⟨5, 0, 1⟩ q53
                        have q73 := Cash.Proof.right1 _ _ _ _ _ q71 (@Cash.Proof.aj ℝ q4 q63 q72)
                        have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q69 q56) (Cash.Proof.node q63 q72)
                        have q75 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q56 q69) q73 q74
                        have q76 := Cash.Proof.mulL _ _ _ _ _ _ q58 (Cash.Proof.mulR _ _ _ _ _ _ q65 q67 q70) q75
                        have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨13, 0, 47⟩) (⟨0, 13, 287⟩) (@Cash.Proof.epsR ℝ q4 q68) (@Eq.refl Bool true)
                        have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 47⟩) (⟨13, 0, 47⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                        have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨13, 0, 47⟩) (⟨0, 39, 15⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                        have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                        let q81 := Cash.Proof.leaf ⟨0, 13, 287⟩ q68
                        let q82 := Cash.Proof.leaf ⟨0, 39, 15⟩ q7
                        let q83 := Cash.Proof.node (Cash.Proof.leaf ⟨13, 0, 47⟩ q49) q82
                        have q84 := Cash.Proof.mulL _ _ _ _ _ _ q77 q80 (@Cash.Proof.aj ℝ q4 q81 q83)
                        have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨13, 0, 47⟩) (⟨0, 13, 287⟩) (@Cash.Proof.epsR ℝ q4 q62) (@Eq.refl Bool true)
                        have q86 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 1⟩) (⟨13, 0, 47⟩) (⟨65, 0, 95⟩) (@Cash.Proof.epsR ℝ q4 q53) (@Eq.refl Bool true)
                        let q87 := Cash.Proof.leaf ⟨0, 13, 287⟩ q62
                        let q88 := Cash.Proof.leaf ⟨65, 0, 95⟩ q53
                        have q89 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ q4 q87 q88)
                        have q90 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q81 q83) (Cash.Proof.node q87 q88)
                        have q91 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q48 q76) (Cash.Proof.mulL _ _ _ _ _ _ q84 q89 q90)
                        have q92 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q40)
                        have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                        have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                        have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                        have q96 := Cash.Proof.mulR _ _ _ _ _ _ q94 q95 (@Cash.Proof.ajs ℝ q4 q8 q55)
                        have q97 := Cash.Proof.mulR _ _ _ _ _ _ q96 q93 (@Cash.Proof.aj ℝ q4 (Cash.Proof.node q55 q8) q57)
                        have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g q2 q17 _ _ (@Cash.Proof.normAtom ℝ q4 g) (@Cash.Proof.normAtom ℝ q4 q2)
                          (@Cash.Proof.aj ℝ _ q17 _)) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.left0 ℝ _ q17 _ _ _ _ (@Cash.Proof.ajs ℝ _ q17 _) (@Cash.Proof.aj ℝ _ _ _))) q97
                        have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C q16 q40 _ 1 (@Cash.Proof.preL ℝ _ g _ q40 q40 1 (@Cash.Proof.epsL ℝ q4 q40))) rfl
                        let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                        have q101 := Cash.Proof.mulL _ _ _ _ _ _ q99 q93 (@Cash.Proof.aj ℝ q4 q100 q57)
                        have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q66) rfl
                        have q103 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q100 q57) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                        have q104 := Cash.Proof.normMul _ _ _ _ _ q98 (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103)
                        have q105 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q104 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q106 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                        have q107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 10) (@Cash.Proof.normAtom ℝ q4 C) q106
                        have q108 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q26 rfl
                        have q109 := Cash.Proof.normMul _ _ _ _ _ q107 (@Cash.Proof.normAtom ℝ q4 g) q108
                        have q110 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨10, 0, 0⟩ q49)
                        have q111 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q109 q110
                        have q112 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                        have q113 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q115 := Cash.Proof.normSub _ _ _ _ _ q105 (Cash.Proof.normNeg _ _ _ q111 q114) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q113 (@Cash.Proof.azr ℝ _ _))
                          (@Cash.Proof.aj ℝ _ _ _))
                        have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 287⟩) (⟨13, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q68) rfl
                        have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨13, 0, 287⟩) (⟨0, 65, 143⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                        let q119 := Cash.Proof.leaf ⟨13, 0, 287⟩ q68
                        have q120 := @Cash.Proof.aj ℝ q4 q119 (Cash.Proof.leaf ⟨0, 65, 143⟩ q49)
                        have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 287⟩) (⟨13, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13, 0, 287⟩) (⟨13, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q53) rfl
                        let q123 := Cash.Proof.leaf ⟨13, 0, 287⟩ q62
                        let q124 := Cash.Proof.leaf ⟨13, 0, 287⟩ q53
                        have q125 := Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ q4 q123 q124)
                        have q126 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q119 (Cash.Proof.leaf ⟨0, 65, 143⟩ q49)) (Cash.Proof.node q123 q124)
                        have q127 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q117 q118 q120) q125 q126
                        have q129 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 13, 287⟩) (⟨13, 0, 287⟩) rfl
                        have q130 := @Cash.Proof.aLeaf ℝ q4 q49 (⟨13, 0, 47⟩) (⟨0, 65, 143⟩) (⟨0, 13, 71⟩) rfl
                        have q131 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 13, 71⟩ q49) q82
                        let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 13, 71⟩ q49) q82
                        have q133 := Cash.Proof.both _ _ _ _ _ _ _ q129 (Cash.Proof.left0 _ _ _ _ _ q130 q131) (@Cash.Proof.azl ℝ q4 q132)
                        have q134 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 13, 287⟩) (⟨13, 0, 287⟩) rfl
                        have q135 := @Cash.Proof.aLeaf ℝ q4 q53 (⟨65, 0, 95⟩) (⟨13, 0, 287⟩) (⟨13, 0, 17⟩) rfl
                        let q136 := Cash.Proof.leaf ⟨13, 0, 17⟩ q53
                        have q137 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azl ℝ q4 q136)
                        have q138 := Cash.Proof.both _ _ _ _ _ _ _ q133 q137 (@Cash.Proof.aj ℝ q4 q132 q136)
                        have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
                        have q143 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q7)
                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                        have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨0, 1, 9⟩) (⟨1, 0, 59⟩) q59 rfl
                        let q146 := Cash.Proof.leaf ⟨1, 0, 59⟩ q53
                        have q147 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 5⟩ q40) q146
                        have q148 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q7)) (Cash.Proof.node q146 (Cash.Proof.leaf ⟨0, 1, 5⟩ q40))
                        have q149 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q141 q142 q143) (Cash.Proof.mulR _ _ _ _ _ _ q144 q145 q147) q148
                        have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 275, 7⟩) (⟨0, 275, 7⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨0, 275, 7⟩) (⟨55, 0, 15⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                        let q152 := Cash.Proof.leaf ⟨55, 0, 15⟩ q7
                        have q153 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 275, 7⟩ Cash.Proof.eps) q152
                        have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 59⟩) (⟨0, 275, 7⟩) (⟨0, 55, 95⟩) (@Cash.Proof.epsR ℝ q4 q53) rfl
                        have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨0, 275, 7⟩) (⟨275, 0, 47⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                        let q156 := Cash.Proof.leaf ⟨0, 55, 95⟩ q53
                        let q157 := Cash.Proof.leaf ⟨275, 0, 47⟩ q40
                        have q158 := Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@Cash.Proof.aj ℝ q4 q156 q157)
                        have q159 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 275, 7⟩ Cash.Proof.eps) q152) (Cash.Proof.node q156 q157)
                        have q160 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q150 q151 q153) q158 q159
                        have q161 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q48 q149) q160
                        have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q163 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨26, 0, 0⟩) rfl) q162
                        have q164 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨26, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 6, 0⟩) rfl
                        have q165 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) q17
                        have q166 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q163 q20 (Cash.Proof.right0 _ _ _ _ _ q164 q165)
                        have q167 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                        have q168 := Cash.Proof.left0 _ _ _ _ _ q167 (@Cash.Proof.azl ℝ q4 q17)
                        have q169 := @Cash.Proof.aj ℝ q4 q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                        have q170 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q166 (Cash.Proof.certify _ _ _ _ q44 q39) (Cash.Proof.right0 _ _ _ _ _ q168 q169)
                        have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q16) rfl
                        have q172 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q55
                        have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q40) rfl
                        have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 rfl
                        let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                        have q176 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q175
                        have q177 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q55) (Cash.Proof.node q175 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40))
                        have q178 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q171 q95 q172) (Cash.Proof.mulL _ _ _ _ _ _ q173 q174 q176) q177
                        have q179 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q11 q170 q178
                        have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨43, 0, 287⟩) (⟨0, 43, 287⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
                        have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43, 0, 287⟩) (⟨43, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                        have q182 := Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ _ _ _)
                        have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨43, 0, 287⟩) (⟨0, 43, 287⟩) (@Cash.Proof.epsR ℝ q4 q53) rfl
                        have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨43, 0, 287⟩) (⟨43, 0, 287⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                        let q185 := Cash.Proof.leaf ⟨0, 43, 287⟩ q53
                        let q186 := Cash.Proof.leaf ⟨43, 0, 287⟩ q40
                        have q187 := Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@Cash.Proof.aj ℝ q4 q185 q186)
                        let q188 := Cash.Proof.leaf ⟨0, 43, 287⟩ q16
                        let q189 := Cash.Proof.leaf ⟨43, 0, 287⟩ q49
                        have q190 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q188 q189) (Cash.Proof.node q185 q186)
                        have q191 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q179 (@Cash.Proof.hpos ℝ q4 (⟨43, 0, 287⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q182 q187 q190)
                        have q192 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 275, 7⟩ Cash.Proof.eps) q188
                        let q193 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 275, 7⟩ Cash.Proof.eps) q188
                        let q194 := Cash.Proof.node q189 q152
                        have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 (@Cash.Proof.ajs ℝ q4 q152 q189) (@Cash.Proof.aj ℝ q4 q193 q194)
                        have q196 := @Cash.Proof.aLeaf ℝ q4 q53 (⟨0, 55, 95⟩) (⟨0, 43, 287⟩) (⟨0, 13, 17⟩) rfl
                        have q197 := @Cash.Proof.aLeaf ℝ q4 q40 (⟨275, 0, 47⟩) (⟨43, 0, 287⟩) (⟨1693, 0, 287⟩) rfl
                        let q198 := Cash.Proof.leaf ⟨0, 13, 17⟩ q53
                        let q199 := Cash.Proof.leaf ⟨1693, 0, 287⟩ q40
                        have q200 := Cash.Proof.both _ _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ q4 q198 q199)
                        have q201 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q193 q194) (Cash.Proof.node q198 q199)
                        have q202 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q161 q191 (Cash.Proof.both _ _ _ _ _ _ _ q195 q200 q201)
                        have q203 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 275, 7⟩) (⟨1693, 0, 47⟩) (⟨43, 0, 47⟩) rfl
                        have q204 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨43, 0, 47⟩ Cash.Proof.eps) q188
                        let q205 := Cash.Proof.node (Cash.Proof.leaf ⟨43, 0, 47⟩ Cash.Proof.eps) q188
                        have q206 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q203 q204) (@Cash.Proof.aj ℝ q4 q205 q194)
                        have q207 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1693, 0, 287⟩) (⟨0, 1693, 287⟩) rfl
                        have q208 := @Cash.Proof.left1 ℝ _ q198 q199 (Cash.Proof.leaf ⟨0, 1693, 287⟩ q40) Cash.Proof.z q198 q207 (@Cash.Proof.azr ℝ q4 q198)
                        have q209 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q205 q194) q198
                        have q210 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1693, 0, 287⟩) (⟨1693, 0, 47⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                        have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1693, 0, 287⟩) (⟨0, 1693, 287⟩) (@Cash.Proof.epsR ℝ q4 q40) rfl
                        have q212 := Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@Cash.Proof.aj ℝ _ _ _)
                        have q213 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify _ _ _ _ q44 q39) q212
                        have q214 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q202 q213 (Cash.Proof.both _ _ _ _ _ _ _ q206 q208 q209)
                        have q215 := @Cash.Proof.cLeaf ℝ q4 q53 (⟨13, 0, 17⟩) (⟨0, 13, 17⟩) rfl
                        have q216 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 43, 47⟩) (⟨43, 0, 47⟩) rfl
                        have q217 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨43, 0, 287⟩) (⟨0, 43, 287⟩) rfl
                        have q218 := Cash.Proof.both _ _ _ _ _ _ _ q216 q217 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q219 := @Cash.Proof.aLeaf ℝ q4 q49 (⟨0, 13, 71⟩) (⟨43, 0, 287⟩) (⟨0, 1, 31⟩) rfl
                        have q220 := @Cash.Proof.aLeaf ℝ q4 q7 (⟨0, 39, 15⟩) (⟨55, 0, 15⟩) (⟨1, 0, 0⟩) rfl
                        have q221 := Cash.Proof.both _ _ _ _ _ _ _ q219 q220 (@Cash.Proof.aj ℝ _ _ q8)
                        let q222 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 31⟩ q49) q8
                        have q223 := Cash.Proof.both _ _ _ _ _ _ _ q218 q221 (@Cash.Proof.azl ℝ q4 q222)
                        have q224 := Cash.Proof.both _ _ _ _ _ _ _ q223 q215 (@Cash.Proof.azr ℝ q4 q222)
                        have q227 := fun (q1 : ¬a + C * (g + q2 + 1) * q2 ≤ a + 10 * C * g) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q115 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q128 := (Cash.Proof.hmul _ _ _ _ _ q116
                          (@Cash.Proof.hpos ℝ q4 (⟨13, 0, 287⟩) rfl) q127 :); have q139 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q91 q128 q138 :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q38 q139
                          (@Cash.Proof.right0 ℝ _ q132 q136 _ _ _ (@Cash.Proof.aj ℝ _ _ q132) (@Cash.Proof.aj ℝ _ _ q136)) :); have q225 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q140 q214 q224 :);
                          have q226 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q29 q225 (@Cash.Proof.both ℝ _ _ _ _ q8 _ _ _ (@Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q7 _ _
                          (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q226 :)
                        exact Classical.byContradiction q227)),fun z => (e z).elim,h⟩

end Game

variable {Ω : Type}

/-- Budget for correcting v with one set of children. Each triple has
three nonnegative bulks, bounding difference widths; further, these
bounds may all have the same width bonus. -/
structure Allows (z : Zoom K) (C p cost : ℝ) (v : Ω → K)
    (x : Children (Ω → K)) : Prop where
  spare : Spare p v x
  paid s : ∃ a : Trio ℝ, ∃ b : ℝ,
    (∀ j, 0 ≤ a j) ∧ 0 ≤ b ∧
    (∀ j, Width z (a j - b) (x s j - v)) ∧
    a.total - b + 10^29*C*p ≤ cost

lemma Watch.Reads.fix {w : Watch K Ω} {u} {v y x d}
    (h : w.Reads u v y) (k : w.Reads u (x-v) d) :
    w.Reads u x (y+d) := by
  intro p
  rw [map_add,map_add,h p,k p, ← map_add, ← map_add, ← map_add, add_sub_cancel]

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {r : Resolution} {C cost : ℝ}
    {v : G.Signal} {x : Children G.Signal}

set_option maxHeartbeats 4000000 in
/-- Realize the correction term of one patch. -/
lemma correct_one (hf : Fuel z C) (hx : Allows z C r.p cost v x)
    (a : Patch K G.Ω r) :
    G.Get (10^13*r.p) (fun U =>
      ∃ d : G.Signal, Width z (cost - 10^12*r.p) d ∧
        ∀ w ∈ U, a.tile.Sound w v →
          ∃ Z, a.Replaces w x Z ∧
            ∀ᶠ n in atTop, ∀ p : w.R.Point, p.e (w.e d) =
              a.value w n p Z - a.value w n p a.tile.x) := by
  obtain ⟨b,s,b0,s0,sm,le⟩ := hx.paid a.share
  have hr := r.big
  have hc := hf.big
  have hg : 32 ≤ 10^14*r.p := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                  have q6 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q7 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q8 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q6) (@Cash.Proof.normNat ℝ q4 10) q7
                                  have q9 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q10 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q11 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q9) (@Cash.Proof.normNat ℝ q4 10) q10
                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q13 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                  have q14 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) q13 rfl
                                  have q15 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q11 q12) (@Cash.Proof.normAtom ℝ q4 r.p) q14
                                  have q16 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps) (⟨100000000000000, 0, 0⟩) (⟨0, 100000000000000, 0⟩) rfl
                                  have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 32) (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.aj ℝ _ _ _)
                                  have q19 := @Cash.Proof.hpos ℝ q4 (⟨3199999999999968, 0, 0⟩) rfl
                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999999999968, 0, 0⟩) (⟨3199999999999968, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q19 q20
                                  have q22 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                  have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q22
                                  have q24 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                  have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q23 q24
                                  have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 hr
                                  have q27 := @Cash.Proof.hpos ℝ q4 (⟨100000000000000, 0, 0⟩) rfl
                                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨0, 3200000000000000, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                  have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                  have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) q29 rfl
                                  have q31 := Cash.Proof.mulL _ _ _ _ _ _ q28 q30 (@Cash.Proof.aj ℝ _ _ _)
                                  have q32 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨3199999999999968, 0, 0⟩) (⟨0, 3200000000000000, 0⟩) (⟨0, 32, 0⟩) rfl
                                  have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000000000000, 0, 0⟩ (Cash.Proof.pre r.p 1 Cash.Proof.eps))
                                  have q34 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 (Cash.Proof.hmul _ _ _ _ _ q26 q27 q31) (Cash.Proof.right0 _ _ _ _ _ q32 q33)
                                  have q36 := fun (q1 : ¬32 ≤ 10 ^ 14 * r.p) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q34
                                    (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q22 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q35 :)
                                  exact Classical.byContradiction q36)
  refine (Get.batch (fun j => G.read6 hf hg (sm j) (a.tile.length j)) _
    (by rw [Fintype.card_fin]; (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                let q3 := rexp (10 ^ 14 * r.p - (10 ^ 13 * r.p + 1))
                                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q5 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q7 rfl
                                have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q9 rfl
                                have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                have q12 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                have q13 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q10 (Cash.Proof.left0 _ _ _ _ _ q11 q12) (@Eq.refl Bool true)
                                have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨198121, 0, 0⟩) (⟨0, 198121, 0⟩) rfl
                                have q15 := Cash.Proof.both _ _ _ _ _ _ _ q11 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q16 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q17 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 124999⟩) (⟨1, 0, 0⟩) q16 rfl
                                have q18 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 198121, 0⟩) (⟨1, 0, 124999⟩) (⟨0, 198121, 124999⟩) q18 rfl
                                have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
                                have q21 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 124999⟩) rfl) q20 (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q13))
                                have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198121, 124999⟩) (⟨198121, 0, 124999⟩) rfl
                                have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q25 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨198121, 0, 124999⟩
                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q24 q21)
                                have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                let q27 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q30 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 32) q30
                                have q32 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.p) q31 q32
                                have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 hr
                                have q35 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                                have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj ℝ _ _ _)
                                have q38 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 31⟩) rfl) q37 (Cash.L.negD _ _ 5 q29 (Cash.L.packD _ _ q34))
                                have q39 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q40 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q42 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q27)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q41 q38)
                                have q43 := @Cash.Proof.hpos ℝ q4 (⟨2880000000000000, 0, 0⟩) rfl
                                have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2880000000000000, 0, 0⟩) (⟨0, 2880000000000000, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨2880000000000000, 0, 0⟩) (⟨90000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) rfl
                                have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
                                have q47 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                have q48 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                have q49 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                have q50 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q48 q49)
                                have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q52 := Cash.Proof.both _ _ _ _ _ _ _ q48 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q53 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
                                have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
                                have q56 := Cash.L.posScaleD _ _ _ 2 q47 q55 (Cash.L.negD _ _ 1 q52 (Cash.L.packD _ _ q50))
                                have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                have q58 := Cash.Proof.both _ _ _ _ _ _ _ q39 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q59 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q58 q56)
                                have q60 := @Cash.Proof.hpos ℝ q4 (⟨1247664923999999090843848550165620359, 0, 6249999999999⟩) rfl
                                have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1247664923999999090843848550165620359, 0, 6249999999999⟩) (⟨0, 1247664923999999090843848550165620359, 6249999999999⟩)
                                  (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q62 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1247664923999999090843848550165620359, 0, 6249999999999⟩) (⟨35999999999999973767298557001, 0, 124999⟩) q18 rfl
                                have q63 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ _ _ _)
                                let q65 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                let q66 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                have q67 := Cash.L.Rules.exp (10 ^ 14 * r.p - (10 ^ 13 * r.p + 1))
                                have q68 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                  (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left q67)
                                have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q70 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                have q71 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) q69 q70
                                have q72 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q72
                                have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 3) q73 q74
                                have q77 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q78 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) q78 (@Eq.refl Bool true)
                                have q80 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 2⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                have q82 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                have q83 := Cash.Proof.both _ _ _ _ _ _ _ q39 q82 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                                have q86 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                have q88 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ _ _)
                                have q89 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                have q90 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q92 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                                have q93 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q94 := Cash.Proof.both _ _ _ _ _ _ _ q22 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q99 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 10)
                                have q100 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q101 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q102 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q99 q100) (@Cash.Proof.normNat ℝ q4 10) q101
                                have q103 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q104 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q105 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q102 q103) (@Cash.Proof.normNat ℝ q4 10) q104
                                have q106 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q107 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q27) rfl
                                have q108 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q105 q106) (@Cash.Proof.normAtom ℝ q4 r.p) q107
                                have q109 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q110 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q102 q103) q109
                                have q111 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q112 := Cash.Proof.powSucc _ _ _ _ _ q110 (@Cash.Proof.normNat ℝ q4 10) q111
                                have q113 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q27) rfl
                                have q114 := Cash.Proof.normMul _ _ _ _ _ q112 (@Cash.Proof.normAtom ℝ q4 r.p) q113
                                have q115 := Cash.Proof.normAdd _ _ _ _ _ q114 (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                                have q116 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨10000000000000, 0, 0⟩) (⟨0, 10000000000000, 0⟩) rfl
                                have q117 := Cash.Proof.both _ _ _ _ _ _ _ q39 q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q118 := @Cash.Proof.aLeaf ℝ q4 q27 (⟨100000000000000, 0, 0⟩) (⟨0, 10000000000000, 0⟩) (⟨90000000000000, 0, 0⟩) rfl
                                have q119 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨90000000000000, 0, 0⟩ q27)
                                have q120 := Cash.Proof.normSub _ _ _ _ _ q108 (Cash.Proof.normNeg _ _ _ q115 q117) (Cash.Proof.right1 _ _ _ _ _ q118 q119)
                                have q121 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q121
                                have q123 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨90000000000000, 0, 0⟩ q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q120 q122 q123) (And.right q67)
                                have q125 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q126 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨90000000000000, 0, 0⟩) (⟨0, 90000000000000, 0⟩) rfl
                                have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                have q129 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q27)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)) Cash.Proof.Kind.eq
                                  (Cash.L.negD _ _ 4 q128 (Cash.L.packD _ _ q124))
                                have q130 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                have q131 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q132 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                have q133 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q131 q132)
                                have q134 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
                                have q136 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ _ _ _)
                                have q137 := Cash.L.posScaleD _ _ _ 1 q130 q136 (Cash.L.packD _ _ q133)
                                have q138 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q137
                                have q139 := @Cash.Proof.hpos ℝ q4 (⟨1247664941999999090843842300165620359, 0, 6249999999999⟩) rfl
                                have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1247664941999999090843842300165620359, 0, 6249999999999⟩) (⟨1247664941999999090843842300165620359, 0, 6249999999999⟩)
                                  (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1247664941999999090843842300165620359, 0, 6249999999999⟩) (⟨0, 17999999999999986883649377561, 62499⟩) q18 rfl
                                have q142 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj ℝ _ _ _)
                                have q143 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1247664941999999090843842300165620359, 0, 6249999999999⟩) (⟨1247664941999999090843848550165620359, 0, 6249999999999⟩) rfl
                                have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1247664941999999090843848550165620359, 0, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q27)
                                have q145 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨0, 17999999999999986883649377561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                have q146 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1247664941999999090843848550165620359, 0, 6249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q27)) (Cash.Proof.node
                                  (Cash.Proof.leaf ⟨0, 17999999999999986883649377561, 62499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65))
                                have q147 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q143 q144) q145 q146
                                have q148 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q129 (Cash.Proof.hmul _ _ _ _ _ q138 q139 q142) q147
                                have q149 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 1247664923999999090843848550165620359, 6249999999999⟩) (⟨1247664941999999090843848550165620359, 0, 6249999999999⟩) (⟨2880000000000000, 0, 0⟩) rfl
                                have q150 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2880000000000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q27)
                                have q151 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨35999999999999973767298557001, 0, 124999⟩)
                                  (⟨0, 17999999999999986883649377561, 62499⟩) (⟨0, 198121, 124999⟩) rfl
                                have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre
                                  (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                have q153 := @Cash.Proof.azr ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩
                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                have q154 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q151 q152) q93 q153
                                have q155 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2880000000000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q27)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩
                                  (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 198121, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                have q156 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q149 q150) q154 q155
                                have q160 := fun (q1 : ¬Nat.cast 3 ≤ q3) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 (Cash.Proof.negLE _ _ _ q1) :); have q81 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4
                                  (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q77 q79 q80) (Cash.L.packD _ _ q76) :); have q87 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q84 q85 q86)
                                  (Cash.L.negD _ _ _ q83 q81) :); have q96 := (fun (q64 : Cash.L.D q66 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q88 q5 (Cash.Proof.left0 _ _ _ _ _ q89 q90) (Cash.Proof.left0 _ _ _ _ _ q91 q92) 1 _ _ 5
                                  (Cash.L.packD _ _ q68) q71 q87 (Cash.L.negD _ _ _ q94 q64) (@Eq.refl Bool true) :); have q97 := (@Cash.L.unpackD ℝ q4 q66 Cash.Proof.Kind.gt (Cash.L.refute _ _ q96) :);
                                  have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q59 q60 q63) q97 (@Cash.Proof.left1 ℝ _ _ _ q66 _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                  (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q157 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q98 q148 q156 :);
                                  have q158 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q43 q46) q157 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q126 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :); have q159 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q158
                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q91 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q159 :)
                                exact Classical.byContradiction q160))).bind le_rfl ?_
  intro U h
  choose f fw f0 read using h
  let Z := a.tile.x + f
  let B j := b j + 10^26*C*r.p
  have wy j : Width z (B j - 1) (a.tile.x j) :=
    ((a.tile.int j).width z).mono (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                       let q6 := Cash.Proof.pre C 1 Cash.Proof.eps
                                       have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q7
                                       have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hc
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                       have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q12
                                       let q14 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                       let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                       have q16 := @Cash.Proof.ajs ℝ q3 q15 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q13 q16
                                       have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hr
                                       have q19 := Cash.Proof.right0 _ _ _ _ _ q12 (@Cash.Proof.azl ℝ q3 q15)
                                       have q20 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q11 q18 q19
                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q14) rfl
                                       have q22 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q14)
                                       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                       have q24 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj ℝ _ _ _)
                                       have q25 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q9 q20 q24
                                       have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                       have q27 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q28 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q29 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q26 q27) (@Cash.Proof.normNat ℝ q3 10) q28
                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q32 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q29 q30) q31
                                       have q33 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q35 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q33) (@Cash.Proof.normNat ℝ q3 10) q34
                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q14) rfl
                                       have q37 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q3 r.p) q36
                                       have q38 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q39 := Cash.Proof.powSucc _ _ _ _ _ q32 (@Cash.Proof.normNat ℝ q3 10) q38
                                       have q40 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q41 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                       have q42 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q39 q40) (@Cash.Proof.normAtom ℝ q3 C) q41
                                       have q43 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q22 rfl
                                       have q44 := Cash.Proof.normMul _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q3 r.p) q43
                                       have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q44 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q46 := Cash.Proof.normSub _ _ _ _ _ q45 q5 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       let q47 := Cash.Proof.pre (b j) 1 Cash.Proof.eps
                                       have q48 := @Cash.Proof.cLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q49 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q50 := Cash.Proof.pre C 1 q14
                                       have q51 := @Cash.Proof.cLeaf ℝ q3 q50 (⟨100000000000000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) rfl
                                       have q52 := Cash.Proof.both _ _ _ _ _ _ _ q49 q51 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q53 := Cash.Proof.both _ _ _ _ _ _ _ q52 q48 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q54 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q46 q53) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                         (@Cash.Proof.aj ℝ _ _ _))
                                       have q56 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 9999999999999999999999999⟩) rfl
                                       have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000000000000000000000, 0⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q50) rfl
                                       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨1, 0, 9999999999999999999999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q59 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000000000000000, 0, 0⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q14) rfl
                                       have q60 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 9999999999999999999999999⟩ Cash.Proof.eps) q15
                                       let q61 := Cash.Proof.leaf ⟨0, 10, 0⟩ q50
                                       have q62 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 9999999999999999999999999⟩ Cash.Proof.eps) q15) q61
                                       have q63 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q60) q57 q62
                                       have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨0, 1, 9999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q3 q47) rfl
                                       have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
                                       have q66 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨288, 0, 0⟩ Cash.Proof.eps) q15
                                       have q67 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2879999999999999999999999999, 0, 9999999999999999999999999⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨288, 0, 0⟩) rfl
                                       let q68 := Cash.Proof.node (Cash.Proof.leaf ⟨288, 0, 0⟩ Cash.Proof.eps) q15
                                       have q69 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q67 q66) (@Cash.Proof.aj ℝ q3 q68 q61)
                                       let q70 := Cash.Proof.leaf ⟨0, 1, 9999999999999999999999999⟩ q47
                                       have q71 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q68 q61) q70
                                       have q72 := @Cash.Proof.hpos ℝ q3 (⟨2879999999999999999999999999, 0, 9999999999999999999999999⟩) rfl
                                       have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2879999999999999999999999999, 0, 9999999999999999999999999⟩) (⟨2879999999999999999999999999, 0, 9999999999999999999999999⟩)
                                         (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q74 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q72 q73
                                       have q76 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                       have q77 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 (Cash.Proof.right0 _ _ _ _ _ q4 q76)
                                       have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q3 q14) rfl
                                       have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                                       have q81 := Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) q80
                                       have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q22 rfl
                                       have q84 := Cash.Proof.mulR _ _ _ _ _ _ q82 q83 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q85 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q77 q81 q84
                                       have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨288, 0, 0⟩) (⟨9, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q50) rfl
                                       have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨288, 0, 0⟩) (⟨0, 288, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
                                       have q89 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q85 (@Cash.Proof.hpos ℝ q3 (⟨288, 0, 0⟩) rfl) q88
                                       have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨288, 0, 0⟩) (⟨0, 288, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨288, 0, 0⟩) (⟨288, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q92 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 288, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨288, 0, 0⟩ q6)
                                       have q93 := Cash.Proof.hmul _ _ _ _ _ q9 (@Cash.Proof.hpos ℝ q3 (⟨288, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q92)
                                       have q94 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 288, 0⟩) (⟨288, 0, 0⟩) rfl
                                       let q95 := Cash.Proof.leaf ⟨9, 0, 0⟩ q50
                                       have q96 := Cash.Proof.left1 _ _ _ _ _ q94 (@Cash.Proof.azr ℝ q3 q95)
                                       have q97 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 288, 0⟩ Cash.Proof.eps) q95
                                       have q98 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q89 q93 (Cash.Proof.right1 _ _ _ _ _ q96 q97)
                                       have q99 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨288, 0, 0⟩) (⟨0, 288, 0⟩) rfl
                                       have q100 := Cash.Proof.left0 _ _ _ _ _ q99 (@Cash.Proof.azl ℝ q3 q15)
                                       have q101 := @Cash.Proof.aLeaf ℝ q3 q50 (⟨0, 10, 0⟩) (⟨9, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ _ q15 _)
                                       have q103 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)) q70
                                       have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q106 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
                                       have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q105 q106
                                       have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 (b0 j)
                                       have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999999999999999999999999⟩) (⟨1, 0, 9999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q3 q47) rfl
                                       have q112 := fun (q1 : ¬10 ^ 25 * r.p ≤ B j - 1) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q75 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.hmul _ _ _ _ _ q55 q56 q65) (Cash.Proof.right0 _ _ _ _ _ q69 q71) :);
                                         have q104 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q75 q98 (Cash.Proof.left0 _ _ _ _ _ q102 q103) :);
                                         have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q104 (Cash.Proof.hmul _ _ _ _ _ q108 q56 q109) (@Cash.Proof.left1 ℝ _ _ q70 _ _ _ (@Cash.Proof.cLeaf ℝ _ q47 _ _ rfl)
                                         (@Cash.Proof.azr ℝ _ _)) :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q110 (@Cash.Proof.both ℝ _ _ _ q15 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl)
                                         (@Cash.Proof.cLeaf ℝ _ q50 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q111 :)
                                       exact Classical.byContradiction q112))
  have wz j : Width z (B j) (Z j) :=
    ((wy j).add ((fw j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                                  let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)
                                  have q7 := @Cash.Proof.ajs ℝ q3 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q7
                                  have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 hc
                                  have q10 := Cash.Proof.right0 _ _ _ _ _ q4 (@Cash.Proof.azl ℝ q3 q6)
                                  have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 q10
                                  have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                  have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q12
                                  let q14 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                  have q15 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                  have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q13 q15
                                  have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 hr
                                  have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR ℝ q3 q14) rfl
                                  have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                  have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 31⟩) rfl) q20
                                  have q22 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                  have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                  have q24 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q14)
                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) q24 rfl
                                  have q26 := Cash.Proof.mulR _ _ _ _ _ _ q23 q25 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q27 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q11 q21 q26
                                  have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                  have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q30 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q29
                                  have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                  have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q30 q17 (Cash.Proof.right0 _ _ _ _ _ q12 q31)
                                  have q33 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q32 q28
                                  have q34 := @Cash.Proof.hpos ℝ q3 (⟨3199999999967999999999999999, 0, 31⟩) rfl
                                  let q35 := Cash.Proof.pre C 1 q14
                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999999967999999999999999, 0, 31⟩) (⟨3199999999967999999999999999, 0, 31⟩) (@Cash.Proof.epsR ℝ q3 q35) rfl
                                  have q37 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q33 q34 q36
                                  have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q39 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                  have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q38 q39
                                  have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 s0
                                  have q42 := Cash.Proof.hadd _ _ _ _ _ q41 q9 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q37 q42 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q6 _ _ _ (@Cash.Proof.aj ℝ _ _ q6) (@Cash.Proof.aj ℝ _ _ _))
                                    (@Cash.Proof.aj ℝ _ _ _))
                                  have q44 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                  have q45 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q44 rfl
                                  have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) (@Cash.Proof.normAtom ℝ q3 C) q45
                                  have q47 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                  have q48 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q49 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q50 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q47 q48) (@Cash.Proof.normNat ℝ q3 10) q49
                                  have q51 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q52 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q53 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q51) (@Cash.Proof.normNat ℝ q3 10) q52
                                  have q54 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q55 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q14) rfl
                                  have q56 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q53 q54) (@Cash.Proof.normAtom ℝ q3 r.p) q55
                                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨1000000000000000, 0, 0⟩) q24 rfl
                                  have q58 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q58
                                  let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps)
                                  have q61 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b j) 1 Cash.Proof.eps)) q60
                                  have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q59 q61
                                  have q63 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b j) 1 Cash.Proof.eps)) q60) (Cash.Proof.leaf ⟨1000000000000000, 0, 0⟩ q35)
                                  have q64 := Cash.Proof.normAdd _ _ _ _ _ q62 (Cash.Proof.normMul _ _ _ _ _ q46 q56 q57) q63
                                  have q65 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q66 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q50 q51) q65
                                  have q67 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q68 := Cash.Proof.powSucc _ _ _ _ _ q66 (@Cash.Proof.normNat ℝ q3 10) q67
                                  have q69 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q44 rfl
                                  have q71 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q69) (@Cash.Proof.normAtom ℝ q3 C) q70
                                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q24 rfl
                                  have q73 := Cash.Proof.normMul _ _ _ _ _ q71 (@Cash.Proof.normAtom ℝ q3 r.p) q72
                                  have q74 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q73 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q75 := Cash.Proof.normSub _ _ _ _ _ q74 q5 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                  have q76 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (b j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q77 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q78 := @Cash.Proof.cLeaf ℝ q3 q35 (⟨100000000000000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) rfl
                                  have q79 := Cash.Proof.both _ _ _ _ _ _ _ q77 q78 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q80 := Cash.Proof.both _ _ _ _ _ _ _ q79 q76 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q81 := Cash.Proof.left0 _ _ _ _ _ q76 (@Cash.Proof.azl ℝ q3 q60)
                                  have q82 := @Cash.Proof.aLeaf ℝ q3 q35 (⟨1000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) (⟨0, 99999999999000000000000000, 0⟩) rfl
                                  let q83 := Cash.Proof.leaf ⟨0, 99999999999000000000000000, 0⟩ q35
                                  have q84 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q83
                                  have q85 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q83) q60
                                  have q86 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q82 q84) q81 q85
                                  have q87 := Cash.Proof.normSub _ _ _ _ _ q64 (Cash.Proof.normNeg _ _ _ q75 q80) q86
                                  have q89 := @Cash.Proof.aLeaf ℝ q3 q35 (⟨3199999999967999999999999999, 0, 31⟩) (⟨0, 99999999999000000000000000, 0⟩) (⟨0, 1, 31⟩) rfl
                                  let q90 := Cash.Proof.leaf ⟨0, 1, 31⟩ q35
                                  have q91 := Cash.Proof.left0 _ _ _ _ _ q89 (@Cash.Proof.aj ℝ q3 q90 q6)
                                  let q92 := Cash.Proof.node q90 q6
                                  have q93 := Cash.Proof.both _ _ _ _ _ _ _ q77 q91 (@Cash.Proof.azl ℝ q3 q92)
                                  have q94 := Cash.Proof.both _ _ _ _ _ _ _ q93 q58 (@Cash.Proof.azr ℝ q3 q92)
                                  have q97 := fun (q1 : ¬b j - s + 10 * C * (10 ^ 14 * r.p) ≤ B j - 1) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q87 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                    have q95 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q43 q88 q94 :); have q96 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q95 (@Cash.Proof.both ℝ _ _ _ q90 q6 _ _ _
                                    (@Cash.Proof.cLeaf ℝ _ q35 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :)
                                  exact Classical.byContradiction q97)))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                    have q3 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                                                                                    have q4 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q6 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q3 q4) (@Cash.Proof.normNat ℝ q2 10) q5
                                                                                    have q7 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                                                                                    have q10 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q11 := Cash.Proof.powSucc _ _ _ _ _ q9 (@Cash.Proof.normNat ℝ q2 10) q10
                                                                                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩)
                                                                                      (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                                    have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                                                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q13 rfl
                                                                                    have q15 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q11 q12) (@Cash.Proof.normAtom ℝ q2 C) q14
                                                                                    have q16 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                                                                                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩)
                                                                                      (Cash.Proof.preL C _ _ _ 1 q16) rfl
                                                                                    have q18 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q2 r.p) q17
                                                                                    have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (b j)) q18 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                    have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q20
                                                                                    have q22 := Cash.Proof.normSub _ _ _ _ _ q19 q21 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                                    have q23 := Cash.Proof.normAdd _ _ _ _ _ q22 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                      (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                                    have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (⟨100000000000000000000000000, 0, 0⟩)
                                                                                      (⟨0, 100000000000000000000000000, 0⟩) rfl
                                                                                    have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (b j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                    have q27 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q19 q26) q26
                                                                                    have q30 := fun (q1 : ¬B j - 1 + 1 ≤ B j) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                      have q29 := (Cash.Proof.hadd _ _ _ _ _ q28 (@Cash.Proof.hz ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                                                                                    exact Classical.byContradiction q30))
  have ws j : Width z (B j - s) (Z j - a.tile.x j) := by
    rw [show Z j = _ + f j from rfl, add_sub_cancel_left]
    exact (fw j).mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                           have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C) q5 q6
                           have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 hc
                           have q9 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                           have q10 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q8 (Cash.Proof.right0 _ _ _ _ _ q4 q9)
                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q12 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q11
                           have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q13
                           let q15 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                           have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                           have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q14 q16
                           have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 hr
                           have q19 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                           have q20 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q12 q18 (Cash.Proof.right0 _ _ _ _ _ q13 q19)
                           have q21 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q15)
                           have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                           have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q10 q20 q22
                           have q24 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre C 1 Cash.Proof.eps)
                           have q25 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q24 rfl
                           have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) (@Cash.Proof.normAtom ℝ q3 C) q25
                           have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                           have q28 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q29 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q30 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q27 q28) (@Cash.Proof.normNat ℝ q3 10) q29
                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q32 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q33 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q31) (@Cash.Proof.normNat ℝ q3 10) q32
                           have q34 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q35 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q15) rfl
                           have q36 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q34) (@Cash.Proof.normAtom ℝ q3 r.p) q35
                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨1000000000000000, 0, 0⟩) q21 rfl
                           have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s) q38
                           have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                           have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q39 q40
                           let q42 := Cash.Proof.pre C 1 q15
                           have q43 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))) (Cash.Proof.leaf
                             ⟨1000000000000000, 0, 0⟩ q42)
                           have q44 := Cash.Proof.normAdd _ _ _ _ _ q41 (Cash.Proof.normMul _ _ _ _ _ q26 q36 q37) q43
                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q46 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q31) q45
                           have q47 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q48 := Cash.Proof.powSucc _ _ _ _ _ q46 (@Cash.Proof.normNat ℝ q3 10) q47
                           have q49 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q50 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q24 rfl
                           have q51 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q48 q49) (@Cash.Proof.normAtom ℝ q3 C) q50
                           have q52 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q21 rfl
                           have q53 := Cash.Proof.normMul _ _ _ _ _ q51 (@Cash.Proof.normAtom ℝ q3 r.p) q52
                           have q54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (b j)) q53 (@Cash.Proof.ajs ℝ _ _ _)
                           have q55 := Cash.Proof.normSub _ _ _ _ _ q54 q39 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q40 (@Cash.Proof.aj ℝ _ _ _))
                           have q56 := @Cash.Proof.cLeaf ℝ q3 q42 (⟨100000000000000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) rfl
                           have q57 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (b j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q58 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q60 := Cash.Proof.both _ _ _ _ _ _ _ q56 q59 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q61 := @Cash.Proof.aLeaf ℝ q3 q42 (⟨1000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) (⟨0, 99999999999000000000000000, 0⟩) rfl
                           have q62 := Cash.Proof.both _ _ _ _ _ _ _ q61 q59 (@Cash.Proof.azr ℝ _ _)
                           have q63 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q55 q60) q62
                           have q65 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 99999999998999999999999999⟩) rfl
                           have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 99999999999000000000000000, 0⟩) (⟨1, 0, 99999999998999999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q42) rfl
                           have q67 := @Cash.Proof.cLeaf ℝ q3 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q69 := fun (q1 : ¬b j - s + 10 * C * (10 ^ 14 * r.p) ≤ B j - s) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                             have q68 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.hmul _ _ _ _ _ q64 q65 q66) q67 :); (Cash.Proof.hfalse q68 :)
                           exact Classical.byContradiction q69))
  refine (G.triform_diff hf hg wz
    (fun j => (wy j).mono (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                               have q3 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
                               have q4 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q5 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q6 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q3 q4) (@Cash.Proof.normNat ℝ q2 10) q5
                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q8 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                               have q10 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q11 := Cash.Proof.powSucc _ _ _ _ _ q9 (@Cash.Proof.normNat ℝ q2 10) q10
                               have q12 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                               have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps)
                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q13 rfl
                               have q15 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q11 q12) (@Cash.Proof.normAtom ℝ q2 C) q14
                               have q16 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre r.p 1 Cash.Proof.eps)
                               have q17 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q16) rfl
                               have q18 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom ℝ q2 r.p) q17
                               have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (b j)) q18 (@Cash.Proof.ajs ℝ _ _ _)
                               have q20 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q20
                               have q22 := Cash.Proof.normSub _ _ _ _ _ q19 q21 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                               have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre r.p 1 Cash.Proof.eps)) (⟨100000000000000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000, 0⟩) rfl
                               have q24 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (b j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                               have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                               have q27 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@Cash.Proof.azr ℝ _ _)) q24 q26
                               have q28 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q19 q25) q27
                               have q30 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q32 := fun (q1 : ¬B j - 1 ≤ B j) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q29 (@Cash.Proof.hpos ℝ q2
                                 (⟨1, 0, 0⟩) rfl) q30 :); (Cash.Proof.hfalse q31 :)
                               exact Classical.byContradiction q32))) ws).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                    have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                                                                    have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q7 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q5) (@Cash.Proof.normNat ℝ q3 10) q6
                                                                                    have q8 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                                                                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q12 := Cash.Proof.powSucc _ _ _ _ _ q10 (@Cash.Proof.normNat ℝ q3 10) q11
                                                                                    let q13 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q13) rfl
                                                                                    have q15 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q3 r.p) q14
                                                                                    have q16 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                    have q17 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10000000000000, 0, 0⟩ q13)
                                                                                    have q19 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q17 q18)
                                                                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q21 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q8) (@Cash.Proof.normNat ℝ q3 10) q20
                                                                                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q23 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q13) rfl
                                                                                    have q24 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q21 q22) (@Cash.Proof.normAtom ℝ q3 r.p) q23
                                                                                    have q25 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨100000000000000, 0, 0⟩) (⟨0, 100000000000000, 0⟩) rfl
                                                                                    have q26 := @Cash.Proof.aLeaf ℝ q3 q13 (⟨10000000000000, 0, 0⟩) (⟨0, 100000000000000, 0⟩) (⟨0, 90000000000000, 0⟩) rfl
                                                                                    have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q13)
                                                                                    have q28 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q24 q25) (Cash.Proof.left1 _ _ _ _ _ q26 q27)
                                                                                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨134, 0, 4⟩) (⟨134, 0, 4⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨134, 0, 4⟩) rfl) q30
                                                                                    have q32 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                    have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q32
                                                                                    have q34 := Cash.Proof.normSub _ _ _ _ _ q24 q33 (@Cash.Proof.ajs ℝ _ _ _)
                                                                                    have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 hg
                                                                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨9, 0, 9⟩) (⟨0, 144, 4⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                    have q37 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨9, 0, 9⟩) (⟨90000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
                                                                                    have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q39 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q3 (⟨9, 0, 9⟩) rfl) q38
                                                                                    have q40 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨134, 0, 4⟩) (⟨0, 144, 4⟩) (⟨0, 2, 0⟩) rfl
                                                                                    have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨90000000000000, 0, 0⟩ q13)
                                                                                    have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q39 (Cash.Proof.right0 _ _ _ _ _ q40 q41)
                                                                                    have q44 := fun (q1 : ¬10 ^ 13 * r.p + 1 + 1 ≤ 10 ^ 14 * r.p) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28
                                                                                      (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q42 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                      (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q43 :)
                                                                                    exact Classical.byContradiction q44)) ?_
  rintro V ⟨d,wd,h⟩
  refine (G.read hf hg wd a.post).use (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                           have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q7 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q5) (@Cash.Proof.normNat ℝ q3 10) q6
                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q9 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q12 := Cash.Proof.powSucc _ _ _ _ _ q10 (@Cash.Proof.normNat ℝ q3 10) q11
                                           let q13 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                           have q14 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q13) rfl
                                           have q15 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom ℝ q3 r.p) q14
                                           have q16 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
                                           have q17 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10000000000000, 0, 0⟩ q13)
                                           have q19 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q17 q18)
                                           have q20 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q21 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q8) (@Cash.Proof.normNat ℝ q3 10) q20
                                           have q22 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q13) rfl
                                           have q24 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q21 q22) (@Cash.Proof.normAtom ℝ q3 r.p) q23
                                           have q25 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨100000000000000, 0, 0⟩) (⟨0, 100000000000000, 0⟩) rfl
                                           have q26 := @Cash.Proof.aLeaf ℝ q3 q13 (⟨10000000000000, 0, 0⟩) (⟨0, 100000000000000, 0⟩) (⟨0, 90000000000000, 0⟩) rfl
                                           have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 90000000000000, 0⟩ q13)
                                           have q28 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q24 q25) (Cash.Proof.left1 _ _ _ _ _ q26 q27)
                                           have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨134, 0, 4⟩) (⟨134, 0, 4⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨134, 0, 4⟩) rfl) q30
                                           have q32 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                           have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q32
                                           have q34 := Cash.Proof.normSub _ _ _ _ _ q24 q33 (@Cash.Proof.ajs ℝ _ _ _)
                                           have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 hg
                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨9, 0, 9⟩) (⟨0, 144, 4⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨9, 0, 9⟩) (⟨90000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q13) rfl
                                           have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                           have q39 := Cash.Proof.hmul _ _ _ _ _ q35 (@Cash.Proof.hpos ℝ q3 (⟨9, 0, 9⟩) rfl) q38
                                           have q40 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨134, 0, 4⟩) (⟨0, 144, 4⟩) (⟨0, 2, 0⟩) rfl
                                           have q41 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨90000000000000, 0, 0⟩ q13)
                                           have q42 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q39 (Cash.Proof.right0 _ _ _ _ _ q40 q41)
                                           have q44 := fun (q1 : ¬10 ^ 13 * r.p + 1 + 1 ≤ 10 ^ 14 * r.p) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                             have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q42 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl)
                                             (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q43 :)
                                           exact Classical.byContradiction q44)) ?_
  rintro W ⟨d',wd',read'⟩ sv su
  refine ⟨d', wd'.mono ?_, ?_⟩
  · have l : a.post.length = 2 := rfl
    rw [l]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q4 := r.p
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := @Cash.Proof.hpos ℝ q5 (⟨3199999999000003, 0, 999996⟩) rfl
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999999000003, 0, 999996⟩) (⟨3199999999000003, 0, 999996⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q8 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q6 q7
     have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 32) q9
     let q11 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q12 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q10 q12
     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hr
     have q15 := @Cash.Proof.hpos ℝ q5 (⟨100000000000000, 0, 999996⟩) rfl
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨100000000000000, 0, 999996⟩) (⟨0, 3200000000000000, 999996⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000000000, 0, 999996⟩) (⟨100000000000000, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q18 := Cash.Proof.mulL _ _ _ _ _ _ q16 q17 (@Cash.Proof.aj ℝ _ _ _)
     have q19 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨3199999999000003, 0, 999996⟩) (⟨0, 3200000000000000, 999996⟩) (⟨0, 1, 0⟩) rfl
     let q20 := Cash.Proof.leaf ⟨100000000000000, 0, 999996⟩ q11
     have q21 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20
     have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.hmul _ _ _ _ _ q14 q15 q18) (Cash.Proof.right0 _ _ _ _ _ q19 q21)
     have q23 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q23
     let q25 := Cash.Proof.pre C 1 Cash.Proof.eps
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q27 := @Cash.Proof.ajs ℝ q5 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q24 q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 hc
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q31 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 999996⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 999996⟩) q31 rfl
     have q33 := Cash.Proof.mulL _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs ℝ _ _ _)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 999996⟩) (⟨0, 1, 0⟩) (⟨0, 100000000000000, 999996⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj ℝ _ _ _)
     let q37 := Cash.Proof.pre q4 1 q25
     have q38 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000000000, 999996⟩ q11)) (Cash.Proof.node (Cash.Proof.leaf ⟨100000000000000, 0, 999996⟩ q37) (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q25))
     have q39 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q22 q29 (Cash.Proof.mulR _ _ _ _ _ _ q36 q33 q38)
     have q40 := @Cash.Proof.normAtom ℝ q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 0))))
     have q41 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q44 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q41 q42) (@Cash.Proof.normNat ℝ q5 10) q43
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q47 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q44 q45) q46
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q49 := Cash.Proof.powSucc _ _ _ _ _ q47 (@Cash.Proof.normNat ℝ q5 10) q48
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q52 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q49 q50) (@Cash.Proof.normAtom ℝ q5 C) q51
     have q53 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q25)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) q53 rfl
     have q55 := Cash.Proof.normMul _ _ _ _ _ q52 (@Cash.Proof.normAtom ℝ q5 q4) q54
     have q56 := Cash.Proof.normAdd _ _ _ _ _ q40 q55 (@Cash.Proof.aj ℝ _ _ _)
     have q57 := @Cash.Proof.normAtom ℝ q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 1))))
     have q58 := Cash.Proof.normAdd _ _ _ _ _ q57 q55 (@Cash.Proof.ajs ℝ _ _ _)
     have q59 := @Cash.Proof.normAtom ℝ q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 2))))
     have q60 := Cash.Proof.normAdd _ _ _ _ _ q59 q55 (@Cash.Proof.aj ℝ _ _ _)
     have q61 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨100000000000000000000000000, 0, 0⟩) (⟨100000000000000000000000000, 0, 0⟩) (⟨200000000000000000000000000, 0, 0⟩) rfl
     let q62 := Cash.Proof.leaf ⟨200000000000000000000000000, 0, 0⟩ q37
     let q63 := @Cash.Proof.pre Real q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q5)
     let q64 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q63
     have q65 := Cash.Proof.left0 _ _ _ _ _ q61 (@Cash.Proof.aj ℝ q5 q62 q64)
     let q66 := @Cash.Proof.pre Real q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q5)
     let q67 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q66
     have q68 := @Cash.Proof.aj ℝ q5 q67 (@Cash.Proof.node Real q5 q62 q64)
     have q69 := Cash.Proof.normAdd _ _ _ _ _ q58 q60 (Cash.Proof.right1 _ _ _ _ _ q65 q68)
     let q70 := @Cash.Proof.pre Real q5 (b (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) Trio.total._proof_1
       (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q5)
     let q71 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q70
     have q72 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨100000000000000000000000000, 0, 0⟩) (⟨200000000000000000000000000, 0, 0⟩) (⟨300000000000000000000000000, 0, 0⟩) rfl
     let q73 := Cash.Proof.leaf ⟨300000000000000000000000000, 0, 0⟩ q37
     have q74 := Cash.Proof.right0 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q5 q73 q64)
     let q75 := Cash.Proof.node q71 q67
     have q76 := @Cash.Proof.aj ℝ q5 q75 (@Cash.Proof.node Real q5 q73 q64)
     have q77 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q71 q67) q74 q76
     let q78 := Cash.Proof.pre s 1 Cash.Proof.eps
     have q79 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 s) q79
     have q81 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q56 q69 q77) q80 (@Cash.Proof.left1 ℝ _ q75 _ _ _ _ (@Cash.Proof.left1 ℝ _ q73 q64 _ _ _ (@Cash.Proof.ajs ℝ _ q64 _) (@Cash.Proof.aj ℝ _ q73 _))
       (@Cash.Proof.aj ℝ _ q75 _))
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 C) q82
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q85 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q44 q45) (@Cash.Proof.normNat ℝ q5 10) q84
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨10000000, 0, 0⟩) (⟨10000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
     have q88 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q85 q86) (@Cash.Proof.normAtom ℝ q5 q4) q87
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨400000000000000, 0, 0⟩) q53 rfl
     have q90 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨300000000000000000000000000, 0, 0⟩) (⟨400000000000000, 0, 0⟩) (⟨300000000000400000000000000, 0, 0⟩) rfl
     let q91 := Cash.Proof.leaf ⟨300000000000400000000000000, 0, 0⟩ q37
     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     let q93 := Cash.Proof.node q92 q64
     have q94 := Cash.Proof.left0 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q5 q91 q93)
     have q95 := @Cash.Proof.aj ℝ q5 q75 (@Cash.Proof.node Real q5 q91 q93)
     have q96 := Cash.Proof.normAdd (Trio.total B - s) _ _ _ _ q81 (Cash.Proof.normMul _ _ _ _ _ q83 q88 q89) (Cash.Proof.left1 _ _ _ _ _ q94 q95)
     have q97 := Cash.Proof.normAdd _ _ _ _ _ q88 (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.ajs ℝ _ _ _)
     have q98 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q99 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000000000000, 0, 0⟩ q11)
     have q100 := Cash.Proof.normAdd _ _ _ _ _ q97 (@Cash.Proof.normOne ℝ q5) (Cash.Proof.left0 _ _ _ _ _ q98 q99)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) q53 rfl
     have q103 := Cash.Proof.mulR _ _ _ _ _ _ q101 q102 (@Cash.Proof.ajs ℝ _ _ _)
     have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C) q100 q103
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨2, 0, 0⟩) (⟨200000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q107 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ _ _ _)
     have q108 := Cash.Proof.normMul _ _ _ _ _ q104 (@Cash.Proof.normNat ℝ q5 2) q107
     have q109 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨300000000000400000000000000, 0, 0⟩) (⟨200000000000000, 0, 0⟩) (⟨300000000000600000000000000, 0, 0⟩) rfl
     have q110 := @Cash.Proof.ajs ℝ q5 q64 (Cash.Proof.leaf ⟨6, 0, 0⟩ q25)
     let q111 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 6, n := nat_lit 0, d := nat_lit 0 } q25) q64
     have q112 := Cash.Proof.left1 _ _ _ _ _ q110 (@Cash.Proof.aj ℝ q5 q92 q111)
     let q113 := Cash.Proof.leaf ⟨300000000000600000000000000, 0, 0⟩ q37
     let q114 := Cash.Proof.node q92 q111
     have q115 := Cash.Proof.both _ _ _ _ _ _ _ q109 q112 (@Cash.Proof.aj ℝ q5 q113 q114)
     have q116 := @Cash.Proof.aj ℝ q5 q75 (@Cash.Proof.node Real q5 q113 q114)
     have q117 := Cash.Proof.normAdd _ _ _ _ _ q96 q108 (Cash.Proof.left1 _ _ _ _ _ q115 q116)
     have q118 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
     have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ q4 _ _ _ q47 (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.mLeaf ℝ _ _ q11 q11 _ _ _ (@Cash.Proof.epsL ℝ q5 q11) rfl)) q118
     let q120 := Cash.Proof.pre cost 1 Cash.Proof.eps
     let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     have q122 := @Cash.Proof.ajs ℝ q5 q121 (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q11)
     have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 cost) q119 q122
     have q124 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1000000000000, 0⟩) (⟨1000000000000, 0, 0⟩) rfl
     have q125 := @Cash.Proof.cLeaf ℝ q5 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 q125 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q127 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q11
     let q128 := Cash.Proof.node q67 q127
     have q129 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q67 q127) (@Cash.Proof.aj ℝ q5 q71 q128)
     have q130 := @Cash.Proof.ajs ℝ q5 q111 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120)
     let q131 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q120) q111
     have q132 := Cash.Proof.left1 _ _ _ _ _ q130 (@Cash.Proof.aj ℝ q5 q92 q131)
     let q133 := Cash.Proof.node q92 q131
     have q134 := Cash.Proof.left1 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q5 q113 q133)
     have q135 := @Cash.Proof.aj ℝ q5 (@Cash.Proof.node Real q5 q71 q128) (@Cash.Proof.node Real q5 q113 q133)
     have q136 := Cash.Proof.normSub _ _ _ _ _ q117 (Cash.Proof.normNeg _ _ _ q123 q126) (Cash.Proof.both _ _ _ _ _ _ _ q129 q134 q135)
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
     have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100000000000000, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q141 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ _ _ q20)
     let q142 := Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 999996 } q70
     let q143 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 999996 } q66) q20
     have q144 := Cash.Proof.mulL _ _ _ _ _ _ q138 q141 (@Cash.Proof.aj ℝ q5 q142 q143)
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨300000000000600000000000000, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨30000000000060000000000000000, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) (@Cash.Proof.epsR ℝ q5 q78) rfl
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) (@Cash.Proof.epsR ℝ q5 q120) rfl
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨600, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
     have q150 := Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj ℝ _ _ _)
     let q151 := Cash.Proof.leaf ⟨0, 100, 999996⟩ q120
     let q152 := Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 999996 } q63
     have q153 := @Cash.Proof.aj ℝ q5 q151 (@Cash.Proof.node Real q5 (@Cash.Proof.leaf Real q5 { p := nat_lit 600, n := nat_lit 0, d := nat_lit 999996 } q25) q152)
     have q154 := Cash.Proof.mulL _ _ _ _ _ _ q146 (Cash.Proof.mulL _ _ _ _ _ _ q147 q150 q153) (@Cash.Proof.aj ℝ _ _ _)
     have q155 := Cash.Proof.mulL _ _ _ _ _ _ q145 q154 (@Cash.Proof.aj ℝ _ _ _)
     have q156 := Cash.Proof.mulL _ _ _ _ _ _ q144 q155 (@Cash.Proof.aj ℝ _ _ _)
     have q158 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨600, 0, 999996⟩) (⟨1000597, 0, 999996⟩) rfl
     let q159 := Cash.Proof.leaf ⟨1000597, 0, 999996⟩ q25
     let q160 := Cash.Proof.node q159 q152
     have q161 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨600, 0, 999996⟩ q25) q152 q26 q159 q160 q158 (@Cash.Proof.aj ℝ q5 q159 q152)
     have q162 := Cash.Proof.right1 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q5 q151 q160)
     let q163 := Cash.Proof.leaf ⟨0, 100, 999996⟩ q78
     let q164 := Cash.Proof.node q151 q160
     have q165 := Cash.Proof.right1 _ _ _ _ _ q162 (@Cash.Proof.aj ℝ q5 q163 q164)
     let q166 := Cash.Proof.leaf ⟨30000000000060000000000000000, 0, 999996⟩ q37
     let q167 := Cash.Proof.node q163 q164
     have q168 := Cash.Proof.right1 _ _ _ _ _ q165 (@Cash.Proof.aj ℝ q5 q166 q167)
     have q169 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q142
     let q170 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } Cash.Proof.eps) q142
     have q171 := Cash.Proof.right0 _ _ _ _ _ q169 (@Cash.Proof.aj ℝ q5 q170 q143)
     have q172 := @Cash.Proof.aj ℝ q5 (@Cash.Proof.node Real q5 q170 q143) (@Cash.Proof.node Real q5 q166 q167)
     have q174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q71 _ _ q40 (@Cash.Proof.normAdd ℝ _ _ _ q64 q67 _ q57 q59 (@Cash.Proof.ajs ℝ _ q64 q67)) (@Cash.Proof.right0 ℝ _ q67 q64 q71 q75 _ (@Cash.Proof.aj ℝ q5 q71 q67)
       (@Cash.Proof.aj ℝ _ q75 q64))) q80 (@Cash.Proof.left1 ℝ _ q75 q64 q92 q93 _ (@Cash.Proof.ajs ℝ _ q64 q92) (@Cash.Proof.aj ℝ _ q75 q93))
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 0⟩) (⟨100000000000000, 0, 0⟩) (⟨10000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q176 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q85 q86) q175
     have q177 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000000000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q178 := Cash.Proof.powSucc _ _ _ _ _ q176 (@Cash.Proof.normNat ℝ q5 10) q177
     have q179 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q25) rfl
     have q180 := Cash.Proof.normMul _ _ _ _ _ q178 (@Cash.Proof.normAtom ℝ q5 C) q179
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000000000000000000000, 0, 0⟩) q53 rfl
     have q182 := Cash.Proof.normMul _ _ _ _ _ q180 (@Cash.Proof.normAtom ℝ q5 q4) q181
     have q183 := Cash.Proof.normAdd (Trio.total b - s) _ _ _ _ q174 q182 (@Cash.Proof.left1 ℝ _ q75 q93 _ _ _ (@Cash.Proof.ajs ℝ _ q93 _) (@Cash.Proof.aj ℝ _ q75 _))
     have q184 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q185 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q186 := Cash.Proof.both _ _ _ _ _ _ _ q184 q185 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q187 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨100000000000000000000000000000, 0, 0⟩) (⟨0, 100000000000000000000000000000, 0⟩) rfl
     have q188 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q189 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q190 := Cash.Proof.both _ _ _ _ _ _ _ q188 q189 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q191 := Cash.Proof.both _ _ _ _ _ _ _ q187 q190 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q192 := Cash.Proof.both _ _ _ _ _ _ _ q186 q191 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q193 := @Cash.Proof.aj ℝ q5 q121 (@Cash.Proof.leaf Real q5 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q63)
     let q194 := Cash.Proof.node q121 (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q63)
     have q195 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q194
     let q196 := Cash.Proof.leaf ⟨0, 100000000000000000000000000000, 0⟩ q37
     let q197 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q78) q194
     have q198 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q193 q195) (@Cash.Proof.aj ℝ q5 q196 q197)
     have q199 := @Cash.Proof.aj ℝ q5 (@Cash.Proof.node Real q5 (@Cash.Proof.leaf Real q5 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q70) (@Cash.Proof.leaf Real q5 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q66))
       (@Cash.Proof.node Real q5 q196 q197)
     have q200 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 cost) (Cash.Proof.normNeg _ _ _ q183 q192) (Cash.Proof.right1 _ _ _ _ _ q198 q199)
     have q201 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q200 le
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000000000000000000000000, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 10000000000000000000000000000000, 999996⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q78) rfl
     have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 999996⟩) (⟨100, 0, 999996⟩) (@Cash.Proof.epsR ℝ q5 q120) rfl
     have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
     have q206 := Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@Cash.Proof.aj ℝ _ _ _)
     let q207 := Cash.Proof.leaf ⟨100, 0, 999996⟩ q78
     let q208 := Cash.Proof.leaf ⟨100, 0, 999996⟩ q120
     let q209 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 999996 } q63
     let q210 := Cash.Proof.node q208 q209
     have q211 := Cash.Proof.mulL _ _ _ _ _ _ q203 q206 (@Cash.Proof.aj ℝ q5 q207 q210)
     let q212 := Cash.Proof.leaf ⟨0, 10000000000000000000000000000000, 999996⟩ q37
     let q213 := Cash.Proof.node q207 q210
     have q214 := Cash.Proof.mulL _ _ _ _ _ _ q202 q211 (@Cash.Proof.aj ℝ q5 q212 q213)
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) (@Cash.Proof.epsR ℝ q5 q70) rfl
     have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
     have q217 := Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@Cash.Proof.aj ℝ _ _ _)
     let q218 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 999996 } q70) (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 999996 } q66)
     have q219 := @Cash.Proof.aj ℝ q5 q218 (@Cash.Proof.node Real q5 q212 q213)
     have q220 := Cash.Proof.hmul _ _ _ _ _ q201 (@Cash.Proof.hpos ℝ q5 (⟨100, 0, 999996⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q217 q214 q219)
     have q221 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q22 (@Cash.Proof.hadd ℝ _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q29 (@Cash.Proof.right0 ℝ _ _ q26 _ _ q26 q23 (@Cash.Proof.azl ℝ _ q26))) q33
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨100000000000000, 0, 999996⟩) (⟨600, 0, 999996⟩) (⟨60000000000000000, 0, 999994000008⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨600, 0, 999996⟩) (⟨0, 600, 999996⟩) (@Cash.Proof.epsR ℝ q5 q25) rfl
     have q224 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ _ _ _)
     have q225 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q221 (@Cash.Proof.hpos ℝ q5 (⟨600, 0, 999996⟩) rfl) q224
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
     have q227 := Cash.Proof.right0 _ _ _ _ _ q23 (@Cash.Proof.azl ℝ q5 q26)
     have q228 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q29 q227
     have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q230 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) q229
     have q231 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
     have q232 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q230 q14 (Cash.Proof.right0 _ _ _ _ _ q9 q231)
     have q233 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q228 q232 q226
     have q234 := @Cash.Proof.hpos ℝ q5 (⟨9969970089999939900120300000000000000, 0, 999994000008⟩) rfl
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9969970089999939900120300000000000000, 0, 999994000008⟩) (⟨9969970089999939900120300000000000000, 0, 999994000008⟩) (@Cash.Proof.epsR ℝ q5 q37) rfl
     have q236 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q233 q234 q235
     have q237 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨60000000000000000, 0, 999994000008⟩) (⟨9969970089999939900120300000000000000, 0, 999994000008⟩) (⟨9969999999999939900000000000000, 0, 999996⟩) rfl
     let q238 := Cash.Proof.leaf ⟨0, 600, 999996⟩ q25
     have q239 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨9969999999999939900000000000000, 0, 999996⟩ q37) q238
     have q240 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q225 q236 (Cash.Proof.left0 _ _ _ _ _ q237 q239)
     have q241 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨0, 10000000000000000000000000000000, 999996⟩) (⟨9969999999999939900000000000000, 0, 999996⟩) (⟨0, 30000000000060100000000000000, 999996⟩) rfl
     let q242 := Cash.Proof.node q238 q209
     have q243 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q209 q238) (@Cash.Proof.aj ℝ q5 q208 q242)
     let q244 := Cash.Proof.node q208 q242
     have q245 := Cash.Proof.left1 _ _ _ _ _ q243 (@Cash.Proof.aj ℝ q5 q207 q244)
     let q246 := Cash.Proof.leaf ⟨0, 30000000000060100000000000000, 999996⟩ q37
     let q247 := Cash.Proof.node q207 q244
     have q248 := Cash.Proof.both _ _ _ _ _ _ _ q241 q245 (@Cash.Proof.aj ℝ q5 q246 q247)
     have q249 := @Cash.Proof.aj ℝ q5 q218 (@Cash.Proof.node Real q5 q246 q247)
     have q250 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q220 q240 (Cash.Proof.left1 _ _ _ _ _ q248 q249)
     have q251 := @Cash.Proof.aLeaf ℝ q5 q37 (⟨30000000000060000000000000000, 0, 999996⟩) (⟨0, 30000000000060100000000000000, 999996⟩) (⟨0, 100000000000000, 999996⟩) rfl
     have q252 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 100, 999996⟩) (⟨100, 0, 999996⟩) rfl
     have q253 := @Cash.Proof.cLeaf ℝ q5 q120 (⟨0, 100, 999996⟩) (⟨100, 0, 999996⟩) rfl
     have q254 := @Cash.Proof.aLeaf ℝ q5 q25 (⟨1000597, 0, 999996⟩) (⟨0, 600, 999996⟩) (⟨1, 0, 0⟩) rfl
     have q255 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) rfl
     have q256 := Cash.Proof.both _ _ _ _ _ _ _ q254 q255 (@Cash.Proof.azr ℝ q5 q26)
     have q257 := @Cash.Proof.both ℝ _ q151 q160 q208 q242 Cash.Proof.z q26 q26 q253 q256 (@Cash.Proof.azl ℝ q5 q26)
     have q258 := @Cash.Proof.both ℝ _ q163 q164 q207 q244 Cash.Proof.z q26 q26 q252 q257 (@Cash.Proof.azl ℝ q5 q26)
     have q259 := Cash.Proof.both _ _ _ _ _ _ _ q251 q258 (@Cash.Proof.aj ℝ _ _ q26)
     have q260 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) rfl
     have q261 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q262 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨100, 0, 999996⟩) (⟨0, 100, 999996⟩) rfl
     have q263 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨100, 0, 999996⟩ q66) q20 (Cash.Proof.leaf ⟨0, 100, 999996⟩ q66) Cash.Proof.z q20 q262 (@Cash.Proof.azl ℝ q5 q20)
     have q264 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q260 q261) q263 q21
     have q265 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100000000000000, 999996⟩ q37) q26)
     have q268 := fun (q1 : ¬Trio.total B - s + 4 * C * (10 ^ 14 * q4) + C * (10 ^ 14 * q4 + Nat.cast 2 + 1) * Nat.cast 2 ≤ cost - 10 ^ 12 * q4) => have q137 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q136
       (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q157 := (Cash.Proof.hmul _ _ _ _ _ q137 (@Cash.Proof.hpos ℝ q5 (⟨100, 0, 999996⟩) rfl) q156 :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q157
       (Cash.Proof.both _ _ _ _ _ _ _ q171 q168 q172) :); have q266 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q173 q250 (Cash.Proof.both _ _ _ _ _ _ _ q264 q259 q265) :);
       have q267 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q266 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q20 _ _ _ q23 (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.both ℝ _ _ _ _ q26 _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q25 _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q267 :)
     exact Classical.byContradiction q268)
  intro w hw sound
  refine ⟨Z,⟨fun j => (sound.read j).fix (read j w (su hw)),?_⟩,?_⟩
  · intro j e
    simp [Z,f0 j (sub_eq_zero.mpr (hx.spare _ j e))]
  · filter_upwards [h w (sv hw)] with n k
    intro p
    rw [read' w hw p,k p,map_sub]
    rfl

variable {σ : Arch K}

lemma _root_.OAI.NumberTheory.RankCircuits.Sharp.Width.half {a : ℝ} {d : Ω → K}
    (hd : Width (.focus σ) a d) :
    Width (.focus σ) a ((-2 : K)⁻¹ • d) := by
  have b : (Zoom.focus σ).Bound 0 (-2 : K)⁻¹ :=
    ⟨by rw [inv_neg]; exact Half.inv_two.neg, fun _ _ => by norm_num [map_ofNat]⟩
  simpa only [zero_add] using hd.smul b

set_option maxHeartbeats 4000000 in
/-- One folio realization, valid wherever the decomposition holds. -/
lemma correct_folio (hf : Fuel (.focus σ) C) (hx : Allows (.focus σ) C r.p cost v x)
    (f : r.Folio K G.Ω) :
    G.Get (2*r.p) (fun U =>
      ∃ y : G.Signal, Width (.focus σ) cost (y - v) ∧
        ∀ w ∈ U, f.Sound w v → f.Eval w x y) := by
  refine (Get.batch (fun i => G.correct_one hf hx (f i)) _
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : ℝ := Nat.cast (Fintype.card (Pages r))
         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q5 := 10 ^ 13 * r.p - 2 * r.p
         let q6 := rexp q5
         let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         let q9 := rexp (10 ^ 12 * r.p)
         let q10 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
         let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
         let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
         let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
         let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
         let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
         let q16 := Cash.Proof.node q11 q15
         let q18 := log q6
         have q19 := @And.left (0 < q6) (q18 = q5) (Cash.L.Rules.exp q5)
         have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
           (@Cash.Proof.azr ℝ _ _)) q19
         let q21 := Cash.Proof.pre q6 1 Cash.Proof.eps
         have q22 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q22
         let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q23 (@Cash.Proof.aj ℝ q8 q13 q24)
         have q27 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 q18)
         have q28 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q29 := @Cash.Proof.left1 ℝ _ q13 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) Cash.Proof.z q13 q28 (@Cash.Proof.azr ℝ q8 q13)
         let q30 := Cash.Proof.pre q18 1 Cash.Proof.eps
         have q31 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
         have q33 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.azr ℝ q8 q32)
         let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
         let q35 := Cash.Proof.node q32 q34
         have q38 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
         have q40 := @Cash.Proof.normNeg ℝ _ q2 q13 q39 (@Cash.Proof.normAtom ℝ q8 q2) q38
         let q41 := Cash.Proof.pre q9 1 Cash.Proof.eps
         let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
         have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) q40 (@Cash.Proof.aj ℝ q8 q42 q39)
         have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (@pages_size r)
         have q45 := @Cash.Proof.cLeaf ℝ q8 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q46 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
         have q48 := @Cash.Proof.both ℝ _ q42 q39 q47 q13 Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q49 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.normAtom ℝ _ _)
         have q50 := @Cash.Proof.cLeaf ℝ q8 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q51 := @Cash.Proof.left0 ℝ _ q47 q13 q42 Cash.Proof.z q13 q50 (@Cash.Proof.azl ℝ q8 q13)
         have q52 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
         have q54 := @Cash.Proof.left0 ℝ _ q53 q32 q11 Cash.Proof.z q32 q52 (@Cash.Proof.azl ℝ q8 q32)
         have q55 := @Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q56 := @Cash.Proof.cLeaf ℝ q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q57 := @Cash.Proof.both ℝ _ q11 q15 q53 q32 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q62 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
         have q63 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
         have q64 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q65 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
         have q66 := Cash.L.log2Upper _ _ q63 (Cash.Proof.left1 _ _ _ _ _ q64 q65)
         have q67 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q68 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q68 rfl
         have q70 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ _ _ _)
         have q71 := Cash.L.posScaleD _ _ _ 1 q62 q70 (Cash.L.packD _ _ q66)
         have q72 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q71
         have q73 := @Cash.Proof.hpos ℝ q8 (⟨19962639071995563857984, 0, 0⟩) rfl
         have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19962639071995563857984, 0, 0⟩) (⟨19962639071995563857984, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨19962639071995563857984, 0, 0⟩) (⟨0, 28799999999993600000000, 0⟩) q68 rfl
         have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
         have q77 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
         have q78 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q79 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q80 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q77 q78) (@Cash.Proof.normNat ℝ q8 10) q79
         have q81 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q82 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q83 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q80 q81) q82
         let q84 := Cash.Proof.pre r.p 1 Cash.Proof.eps
         have q85 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q84) rfl
         have q86 := Cash.Proof.normMul _ _ _ _ _ q83 (@Cash.Proof.normAtom ℝ q8 r.p) q85
         have q87 := Cash.Proof.normSub _ _ _ _ _ q86 (@Cash.Proof.normNeg ℝ _ _ q11 q53 (@Cash.Proof.normAtom ℝ _ _) q55) (@Cash.Proof.ajs ℝ _ _ q53)
         have q88 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 (And.right (Cash.L.Rules.exp (10 ^ 12 * r.p)))
         have q89 := @Cash.Proof.cLeaf ℝ q8 q84 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
         have q90 := Cash.Proof.both _ _ _ _ _ _ _ q52 q89 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         let q91 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q84
         have q92 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q11 q91) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q90 (Cash.L.packD _ _ q88))
         have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q10) (@Eq.refl Bool true)
         have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q84) rfl
         have q95 := @Cash.Proof.aj ℝ q8 q53 (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q84)
         have q96 := Cash.Proof.heqMul _ _ _ q92 (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95)
         have q97 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q72 q73 q76) q96 (@Cash.Proof.both ℝ _ _ _ q53 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q53) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have q102 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
         have q103 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
         have q104 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have q105 := Cash.L.log2Lower _ _ q63 (Cash.Proof.left0 _ _ _ _ _ q103 q104)
         have q106 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q107 := Cash.Proof.both _ _ _ _ _ _ _ q103 q106 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q108 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q68 rfl
         have q110 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ _ _ _)
         have q111 := Cash.L.posScaleD _ _ _ 2 q102 q110 (Cash.L.negD _ _ 1 q107 (Cash.L.packD _ _ q105))
         have q112 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q113 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
         have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q115 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q114 q111)
         have q116 := @Cash.Proof.hpos ℝ q8 (⟨19962638783995563858048, 0, 0⟩) rfl
         have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨19962638783995563858048, 0, 0⟩) (⟨0, 19962638783995563858048, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q118 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨19962638783995563858048, 0, 0⟩) (⟨28799999999993600000000, 0, 0⟩) q68 rfl
         have q119 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ _ _ _)
         have q120 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
         have q121 := @Cash.Proof.cLeaf ℝ q8 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q122 := Cash.Proof.both _ _ _ _ _ _ _ q120 q121 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q123 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
         have q124 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 32) q123
         have q125 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
         have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 r.p) q124 q125
         have q127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q126 (big r)
         have q128 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q8 q84) rfl
         have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ _ _ _)
         have q131 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 31⟩) rfl) q130 (Cash.L.negD _ _ 5 q122 (Cash.L.packD _ _ q127))
         have q132 := @Cash.Proof.cLeaf ℝ q8 q84 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
         have q133 := Cash.Proof.both _ _ _ _ _ _ _ q112 q132 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q134 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q84)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q133 q131)
         have q135 := @Cash.Proof.hpos ℝ q8 (⟨287999999999936, 0, 0⟩) rfl
         have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨287999999999936, 0, 0⟩) (⟨0, 287999999999936, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨287999999999936, 0, 0⟩) (⟨8999999999998, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q84) rfl
         have q138 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ _ _ _)
         have q139 := @Cash.Proof.hpos ℝ q8 (⟨1, 0, 9999999999997⟩) rfl
         have q140 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q84) rfl
         have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.normAtom ℝ q8 r.p) q140
         have q142 := @Cash.Proof.cLeaf ℝ q8 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have q143 := @Cash.Proof.aLeaf ℝ q8 q84 (⟨10000000000000, 0, 0⟩) (⟨0, 2, 0⟩) (⟨9999999999998, 0, 0⟩) rfl
         have q144 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
         have q145 := Cash.Proof.powSucc _ _ _ _ _ q83 (@Cash.Proof.normNat ℝ q8 10) q144
         have q146 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q84) rfl
         have q147 := Cash.Proof.normMul _ _ _ _ _ q145 (@Cash.Proof.normAtom ℝ q8 r.p) q146
         have q148 := Cash.Proof.normSub _ _ _ _ _ q147 (Cash.Proof.normNeg _ _ _ q141 q142) q143
         have q149 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q150 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q18) q149
         have q151 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨9999999999998, 0, 0⟩ q84) q34
         have q152 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q148 q150 q151) (And.right (Cash.L.Rules.exp q5))
         have q153 := Cash.Proof.mLeaf _ _ _ (⟨9999999999998, 0, 0⟩) (⟨1, 0, 9999999999997⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q84) rfl
         have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999999999997⟩) (⟨0, 1, 9999999999997⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
         have q155 := Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ _ _ _)
         have q156 := Cash.L.posScaleD _ _ _ 4 q139 q155 (Cash.L.packD _ _ q152)
         have q157 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (Cash.Proof.leaf ⟨0, 1, 9999999999997⟩ q30)) Cash.Proof.Kind.eq q156
         have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9999999999998, 0⟩) (⟨0, 9999999999998, 0⟩) (@Cash.Proof.epsR ℝ q8 q84) rfl
         have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999999999997⟩) (⟨0, 9999999999998, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
         have q160 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj ℝ _ _ _)
         have q161 := @Cash.Proof.aLeaf ℝ q8 q84 (⟨8999999999998, 0, 0⟩) (⟨0, 9999999999998, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
         let q162 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
         have q163 := Cash.Proof.right0 _ _ _ _ _ q161 (@Cash.Proof.aj ℝ q8 q91 q162)
         let q164 := Cash.Proof.node q91 q162
         have q165 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 287999999999936, 0⟩ Cash.Proof.eps) q164
         have q166 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q134 q135 q138) (Cash.Proof.heqMul _ _ _ q157 q160) (Cash.Proof.left1 _ _ _ _ _ q163 q165)
         have q167 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨0, 19962638783995563858048, 0⟩) (⟨0, 287999999999936, 0⟩) (⟨0, 19962639071995563857984, 0⟩) rfl
         have q168 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨28799999999993600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164
         have q169 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 19962639071995563857984, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨28799999999993600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q164)
         have q170 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q115 q116 q119) q166 (Cash.Proof.both _ _ _ _ _ _ _ q167 q168 q169)
         have q171 := @Cash.Proof.right1 ℝ _ q91 q162 q34 Cash.Proof.z q91 q31 (@Cash.Proof.azr ℝ q8 q91)
         have q172 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨28799999999993600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91
         let q173 := Cash.Proof.node (Cash.Proof.leaf ⟨28799999999993600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q91
         have q174 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q171 q172) (@Cash.Proof.aj ℝ q8 q32 q173)
         have q175 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 19962639071995563857984, 0⟩ Cash.Proof.eps) (Cash.Proof.node q32 q173)
         have q177 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨19962639071995563857984, 0, 0⟩) (⟨0, 19962639071995563857984, 0⟩) rfl
         have q178 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨19962639071995563857984, 0, 0⟩ Cash.Proof.eps) q53 (Cash.Proof.leaf ⟨0, 19962639071995563857984, 0⟩ Cash.Proof.eps) Cash.Proof.z q53 q177 (@Cash.Proof.azl ℝ q8 q53)
         have q179 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 28799999999993600000000, 0⟩) (⟨28799999999993600000000, 0, 0⟩) rfl
         have q180 := Cash.Proof.both _ _ _ _ _ _ _ q179 q89 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
         have q181 := Cash.Proof.right1 _ _ _ _ _ q180 (@Cash.Proof.azr ℝ q8 q32)
         have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 q181 (@Cash.Proof.aj ℝ q8 q53 q32)
         have q185 := fun (q1 : ¬q2 ≤ q6) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (fun (q17 : Cash.L.D q13 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
           (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q13) q27 q29 q33 _ 1 1 _ q17 (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26) (@Cash.L.topD ℝ q8 q35) (@Eq.refl Bool true) :); have q60 := (fun (q7 : Cash.L.D q16 2) =>
           have q58 := (@Cash.L.negD ℝ _ q16 (Cash.Proof.node q53 q32) 2 q57 q7 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q13) q49 q51 q54 _ _ 6 1 (Cash.L.refute _ _ q37) (@Cash.L.topD ℝ q8 q42)
           (Cash.L.negD _ _ 5 q48 (Cash.L.packD _ _ q44)) q58 (@Eq.refl Bool true) :) :); have q61 := (@Cash.L.unpackD ℝ q8 q16 Cash.Proof.Kind.ge (Cash.L.refute _ _ q60) :); have q100 := (fun (q98 : Cash.L.D q35 6) =>
           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q13) q27 q29 q33 _ 1 1 _ (@Cash.L.topD ℝ q8 q13) (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26) q98 rfl :);
           have q101 := (@Cash.L.unpackD ℝ q8 q35 Cash.Proof.Kind.gt (Cash.L.refute _ _ q100) :); have q176 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q101 q170 (Cash.Proof.right1 _ _ _ _ _ q174 q175) :);
           have q183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q97 q176 q182 :); have q184 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q183 q57 :); (Cash.Proof.hfalse q184 :)
         exact Classical.byContradiction q185))).map ?_
  intro U h
  choose d wd hd using h
  refine ⟨v + (-2 : K)⁻¹ • ∑ i, d i, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (Width.sum (fun i _ => wd i) (by rw [Finset.card_univ]; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : ℝ := Nat.cast (Fintype.card (Pages r))
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                   let q4 := 10 ^ 12 * r.p
                                                                   let q5 := cost - (cost - q4)
                                                                   let q6 := rexp q5
                                                                   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                   let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                   let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                                   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                   let q13 := rexp q4
                                                                   let q14 := log q13
                                                                   let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                                   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                                   let q18 := log q6
                                                                   have q19 := @And.left (0 < q6) (q18 = q5) (Cash.L.Rules.exp q5)
                                                                   have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                     (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q19
                                                                   let q21 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                   have q22 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) q22
                                                                   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                                                                   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q23 (@Cash.Proof.aj ℝ q8 q10 q24)
                                                                   have q27 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 q18)
                                                                   have q28 := @Cash.Proof.cLeaf ℝ q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q29 := @Cash.Proof.left1 ℝ _ q10 q24 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) Cash.Proof.z q10 q28 (@Cash.Proof.azr ℝ q8 q10)
                                                                   let q30 := Cash.Proof.pre q18 1 Cash.Proof.eps
                                                                   have q31 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q32 := Cash.Proof.left1 _ _ _ _ _ q31 (@Cash.Proof.azr ℝ q8 q12)
                                                                   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                                                   let q34 := Cash.Proof.node q12 q33
                                                                   have q37 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                   have q39 := @Cash.Proof.normNeg ℝ _ q2 q10 q38 (@Cash.Proof.normAtom ℝ q8 q2) q37
                                                                   let q40 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                                                   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                                   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q13) q39 (@Cash.Proof.aj ℝ q8 q41 q38)
                                                                   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (@pages_size r)
                                                                   have q44 := @Cash.Proof.cLeaf ℝ q8 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q45 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q46 := @Cash.Proof.both ℝ _ q41 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                   have q49 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q50 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                   have q53 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q8 10)
                                                                   have q54 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                   have q56 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q53 q54) (@Cash.Proof.normNat ℝ q8 10) q55
                                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                   have q59 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q56 q57) q58
                                                                   let q60 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q60) rfl
                                                                   have q62 := Cash.Proof.normMul _ _ _ _ _ q59 (@Cash.Proof.normAtom ℝ q8 r.p) q61
                                                                   have q63 := @Cash.Proof.cLeaf ℝ q8 q60 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
                                                                   have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 cost) (Cash.Proof.normNeg _ _ _ q62 q63) (@Cash.Proof.ajs ℝ _ _ _)
                                                                   have q65 := @Cash.Proof.cLeaf ℝ q8 q60 (⟨0, 1000000000000, 0⟩) (⟨1000000000000, 0, 0⟩) rfl
                                                                   have q66 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre cost 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                   have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 cost) (Cash.Proof.normNeg _ _ _ q64 q67) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q66 (@Cash.Proof.azr ℝ _ _))
                                                                   have q69 := @Cash.Proof.cLeaf ℝ q8 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q18) q69
                                                                   let q71 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q60
                                                                   have q72 := Cash.Proof.normSub _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ q8 q71 q33)
                                                                   have q73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 (And.right (Cash.L.Rules.exp q5))
                                                                   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1, 0, 999999999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q60) rfl
                                                                   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999999999⟩) (⟨0, 1, 999999999999⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
                                                                   have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q77 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999999999⟩) rfl) q76 (Cash.L.packD _ _ q73)
                                                                   have q78 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 999999999999⟩ q30)) Cash.Proof.Kind.eq q77
                                                                   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (⟨0, 1000000000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q60) rfl
                                                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999999999⟩) (⟨0, 1000000000000, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q30) rfl
                                                                   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q82 := @And.right (0 < q13) (q14 = q4) (Cash.L.Rules.exp q4)
                                                                   have q83 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q14) q83
                                                                   have q85 := Cash.Proof.normSub _ _ _ _ _ q62 q84 (@Cash.Proof.aj ℝ q8 q71 q16)
                                                                   have q86 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q82
                                                                   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999999999⟩) (⟨0, 1, 999999999999⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                                   have q88 := Cash.Proof.mulL _ _ _ _ _ _ q74 q87 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q89 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999999999⟩) rfl) q88 (Cash.L.packD _ _ q86)
                                                                   have q90 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 999999999999⟩ q15)) Cash.Proof.Kind.eq q89
                                                                   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q60) rfl
                                                                   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999999999⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                                                                   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj ℝ q8 q71 q16)
                                                                   have q101 := fun (q1 : ¬q2 ≤ q6) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q17 : Cash.L.D q10 6) =>
                                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q27 q29 q32 _ 1 1 _ q17 (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26)
                                                                     (@Cash.L.topD ℝ q8 q34) (@Eq.refl Bool true) :); have q48 := (fun (q7 : Cash.L.D (Cash.Proof.node q12 q16) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) (@Cash.L.linkGiven ℝ _ _ q13 _ _ (@Cash.Proof.normAtom ℝ _ q13) (@Cash.Proof.normAtom ℝ _ q14))
                                                                     (@Cash.Proof.left0 ℝ _ _ q10 _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q10)) (@Cash.Proof.left1 ℝ _ q12 q16 _ _ q12
                                                                     (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) _ _ 6 _ (Cash.L.refute _ _ q36) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q46
                                                                     (Cash.L.packD _ _ q43)) q7 rfl :); have q52 := (@Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) Cash.Proof.Kind.ge
                                                                     (Cash.L.negD _ _ _ q51 (Cash.L.refute _ _ q48)) :); have q96 := (fun (q94 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                     (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) q27 q29 q32 _ 1 1 _ (@Cash.L.topD ℝ q8 q10) (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q26) q94 rfl :);
                                                                     have q97 := (@Cash.L.unpackD ℝ q8 q34 Cash.Proof.Kind.gt (Cash.L.refute _ _ q96) :); have q98 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q90 q93) q97
                                                                     (@Cash.Proof.both ℝ _ q71 q16 q12 q33 _ _ _ (@Cash.Proof.ajs ℝ _ q71 q12) (@Cash.Proof.aj ℝ _ q16 q33) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                     have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q78 q81) q98 (@Cash.Proof.both ℝ _ _ _ _ _ q12 q16 _
                                                                     (@Cash.Proof.right1 ℝ _ q12 q71 _ _ q12 q65 (@Cash.Proof.azr ℝ q8 q12)) (@Cash.Proof.right1 ℝ _ q16 q33 _ _ q16 q69 (@Cash.Proof.azr ℝ _ q16))
                                                                     (@Cash.Proof.aj ℝ _ q12 q16)) :); have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q99 (@Cash.Proof.both ℝ _ _ _ q12 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _
                                                                     (@Eq.refl Bool true)) q83 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q100 :)
                                                                   exact Classical.byContradiction q101))).half
  intro w hw sound
  choose Z g k using fun i => hd i w hw (sound.sound i)
  refine ⟨Z,g,?_⟩
  filter_upwards [eventually_all.mpr k] with n hn
  intro p
  simp only [map_add,map_smul,map_sum,fun i => hn i p]
  rw [sound.decomp n p, Finset.sum_sub_distrib, smul_sub, add_sub_cancel]

end Game

/-- Joint propagation properties for two corrected signals. -/
structure Correct (prec : ℝ) (w : Watch K Ω) (v : Ω → K)
    (x : Bool → Children (Ω → K)) (y : Bool → Ω → K) : Prop where
  cross {c : w.R.Hue} {a b} : (∀ s j, c.Like (w.e (x a s j)) (w.e (x b s j))) →
    c.Like (w.e (y a)) (w.e (y b))
  base {c : w.R.Hue} {a} : (∀ s j, c.Like (w.e (x a s j)) (w.e v)) →
    c.Like (w.e (y a)) (w.e v)
  track {T : w.R.Track} {a} {p : w.R.Point} {k} : Funded prec w T (x a) p k →
    T.port k p.r (p.e (w.e (y a)))

namespace Game

/-- Correct a sign signal in two ways, preserving positive-slice
equivalences and forwarding tracking from the children. -/
theorem correct [CharZero K] (G : Game K) [G.Live] {σ : Arch K} {C p : ℝ}
    (hf : Fuel (.focus σ) C) (hp : 32 ≤ p) {v : G.Signal} (hv : Sign v)
    {x : Bool → Children G.Signal} {cost : Bool → ℝ}
    (hx : ∀ a, Allows (.focus σ) C p (cost a) v (x a)) :
    G.Get p (fun U =>
      ∃ y : Bool → G.Signal, (∀ a, Width (.focus σ) (cost a) (y a - v)) ∧
        ∀ w ∈ U, Correct p w v x y) := by
  refine (G.folio ⟨p,hp⟩ hv).bind le_rfl ?_

  rintro U ⟨f,sound⟩
  refine (Get.pair (fun a => G.correct_folio (r := ⟨p,hp⟩) hf (hx a) f)).use
    (by change _ ≤ 2*p-1; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre p 1 Cash.Proof.eps)
                           have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q4 rfl
                           have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 p) q5
                           have q7 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q7
                           have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q13 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q8 q9) q12
                           have q14 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                           have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p) (@Cash.Proof.normOne ℝ q3) q14
                           have q16 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q17 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                           have q19 := Cash.Proof.normSub _ _ _ _ _ q15 q13 (Cash.Proof.both _ _ _ _ _ _ _ q16 q17 q18)
                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q22 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨30, 0, 0⟩) rfl) q21
                           have q23 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                           have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q23
                           have q25 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                           have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p) q24 q25
                           have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 hp
                           have q28 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨30, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p 1 Cash.Proof.eps))
                           have q30 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q27 (Cash.Proof.right0 _ _ _ _ _ q28 q29)
                           have q31 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                           have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q35 := fun (q1 : ¬p + 1 ≤ 2 * p - 1) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (Cash.Proof.negLE _ _ _ q1) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q30 q33 :);
                             (Cash.Proof.hfalse q34 :)
                           exact Classical.byContradiction q35)) ?_
  intro V h sub
  choose y wy hy using h
  refine ⟨y,wy,?_⟩
  intro w hw
  have e := sound w (sub hw)
  have g a := hy a w hw e
  exact ⟨fun h => (g _).like (g _) h,
    fun h => (g _).like e.eval h,
    fun h => (g _).track h⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
