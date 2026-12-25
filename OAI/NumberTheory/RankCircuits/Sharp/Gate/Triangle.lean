-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Separation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage Game

variable {K : Type} [Field K] {Ω : Type}

namespace Resolution

def det (s t : Trio ℝ) :=
  (s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)

variable {r : Resolution}

set_option maxHeartbeats 4000000 in
/-- Choose the second separating direction. -/
lemma pick {s : Trio ℝ} (h : s 2 + r.gap ≤ s 0) :
    ∃ j : Fin 3, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t : Trio ℝ, (a+b)*(t 2 + r.gap) ≤ a*t 0 + b*t 1 →
        r.gap^2 ≤ |det (s.shift j) t| := by
  have hg := r.gap_pos
  by_cases low : s 1 ≤ s 2
  · refine ⟨0,s 2 - s 1,s 0 - s 2,by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instNeZeroSucc 2
                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 2))))
                                      have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 1))))
                                      let q6 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                      have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q8 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                      have q9 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6)
                                      have q10 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q5 q7) q9
                                      have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q10 low
                                      have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q13 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q15 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6)
                                        (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8))
                                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q14) q15
                                      have q19 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                        (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                        (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))))) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16
                                        (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q11 q17 q14) :)
                                      exact Classical.byContradiction q19),by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Nat.instNeZeroSucc 2
                                                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                               have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                 (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                                                                               have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat
                                                                                 (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                                                                               have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q3 (gap r)) (@Cash.Proof.aj ℝ _ _ _)
                                                                               let q7 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                               have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               let q9 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                                                                               have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                               let q12 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                               have q13 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                               have q14 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7) (@Cash.Proof.node Real q3
                                                                                 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12)
                                                                                 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9))
                                                                               have q15 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q6 q11) (Cash.Proof.right1 _ _ _ _ _ q13 q14)
                                                                               have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 h
                                                                               have q17 := Cash.Proof.normSub _ _ _ _ _ q4 (@Cash.Proof.normNeg ℝ _ _ _ _ q5 q8) (@Cash.Proof.ajs ℝ _ _ _)
                                                                               have q18 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q19 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                               let q21 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12
                                                                               have q22 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7) q21)
                                                                               have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q17 q20) q22
                                                                               have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (gap r)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                 (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) hg
                                                                               have q26 := @Cash.Proof.aj ℝ q3 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                                               have q27 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7) (@Cash.Proof.node Real q3 q21
                                                                                 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9))
                                                                               have q30 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub)
                                                                                 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                                 (nat_lit 3))) q2 (nat_lit 0)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))))) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                 have q28 := (Cash.Proof.hadd _ _ _ _ _ q24 q25 (Cash.Proof.left1 _ _ _ _ _ q26 q27) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q28
                                                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.both ℝ _ _ _ q21 _ _ _ _ q19 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                                                                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q29 :)
                                                                               exact Classical.byContradiction q30),fun t e => ?_⟩
    change _ ≤ |(s 0 - s 2)*(t 1 - t 2) - (s 1 - s 2)*(t 0 - t 2)|
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := gap r
     have q3 := @Nat.instNeZeroSucc 2
     let q4 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))
     let q5 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))
     let q6 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))
     let q7 := @HSub.hSub Real Real Real (@instHSub Real instSub) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real (@instHSub Real instSub) q4 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t
       (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
       (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real
       (@instHSub Real instSub) q6 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
       (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2))))))
     let q8 := |q7|
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q10 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) hg
     let q11 := Cash.Proof.pre q6 (nat_lit 1) Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) q12
     let q14 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
     have q15 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q14) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11)
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q13 q15
     have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 low
     have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q11)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
     let q22 := Cash.Proof.pre q2 1 q14
     let q23 := Cash.Proof.pre q2 (nat_lit 1) q11
     let q24 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q23
     have q25 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q22) q24
     have q26 := Cash.Proof.hmul _ _ _ _ _ q10 q17 (Cash.Proof.mulR _ _ _ _ _ _ q19 q21 q25)
     have q27 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q29 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ _ q2)) q28
     let q30 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
     have q31 := @Cash.Proof.cLeaf ℝ q9 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) q31
     let q33 := Cash.Proof.pre q2 2 Cash.Proof.eps
     let q34 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30
     have q35 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q34
     have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.aj ℝ _ _ _)
     have q38 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q39 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q40 := @Cash.Proof.cLeaf ℝ q9 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q38 q40 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q42 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
     let q43 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q42
     have q44 := @Cash.Proof.ajs ℝ q9 q43 (@Cash.Proof.node Real q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q14) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q39))
     have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (Cash.Proof.normNeg _ _ _ q37 q41) q44
     have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 h
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
     let q49 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q22
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     have q51 := Cash.Proof.mulR _ _ _ _ _ _ q47 q48 (@Cash.Proof.ajs ℝ q9 q49 q50)
     have q52 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q42)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
     let q54 := Cash.Proof.pre q2 (nat_lit 1) q42
     let q55 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q54
     have q56 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q50 q49) q55
     have q57 := Cash.Proof.hmul _ _ _ _ _ q10 q46 (Cash.Proof.mulR _ _ _ _ _ _ q51 q53 q56)
     have q58 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0))))
     let q59 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q60 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q59)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
     have q62 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q59)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
     let q64 := Cash.Proof.pre q5 (nat_lit 1) q59
     let q65 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q64
     let q66 := Cash.Proof.pre q6 (nat_lit 1) q59
     let q67 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q66
     have q68 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.ajs ℝ q9 q65 q67)
     have q69 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1))))
     let q70 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q71 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q70)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q73 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q70)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
     let q75 := Cash.Proof.pre q5 (nat_lit 1) q70
     let q76 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q75
     let q77 := Cash.Proof.pre q4 (nat_lit 1) q70
     let q78 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q77
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q72 q74 (@Cash.Proof.ajs ℝ q9 q76 q78)
     have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 q43 _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ q9 q5) q38) (@Cash.Proof.ajs ℝ _ q43 _)) q69 q79
     have q81 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q16 q58 q68) q80 (@Cash.Proof.both ℝ _ q67 q65 q78 q76 _ _ _ (@Cash.Proof.ajs ℝ _ q67 q78) (@Cash.Proof.ajs ℝ _ q65 q76) (@Cash.Proof.aj ℝ _ _ _))
     let q82 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q83 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q82)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
     have q85 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q82)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     let q87 := Cash.Proof.pre q6 (nat_lit 1) q82
     let q88 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q87
     let q89 := Cash.Proof.pre q4 (nat_lit 1) q82
     let q90 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q89
     have q91 := Cash.Proof.mulL _ _ _ _ _ _ q84 q86 (@Cash.Proof.aj ℝ q9 q88 q90)
     have q92 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q11)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 rfl
     have q94 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q42)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     have q96 := @Cash.Proof.mulL ℝ _ (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11) q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q24 q55 (Cash.Proof.node q55 q24) q93 q95 (@Cash.Proof.ajs ℝ q9 q24 q55)
     have q97 := Cash.Proof.mulR _ _ _ _ _ _ q91 q96 (@Cash.Proof.aj ℝ _ _ _)
     have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ q16 (@Cash.Proof.normSub ℝ _ q4 q5 q43 _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ q9 q5) q38)
       (@Cash.Proof.ajs ℝ _ q43 _)) (@Cash.Proof.both ℝ _ _ _ _ q43 _ _ _ q38 (@Cash.Proof.aj ℝ _ _ q43) (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.normAdd ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q9 q2)
       (@Cash.Proof.aj ℝ _ _ _)) q97
     have q99 := @Cash.Proof.cLeaf ℝ q9 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q100 := @Cash.Proof.cLeaf ℝ q9 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
     let q102 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q89
     have q103 := @Cash.Proof.both ℝ _ q88 q90 q101 q102 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q100 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q104 := @Cash.Proof.cLeaf ℝ q9 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q105 := @Cash.Proof.cLeaf ℝ q9 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
     let q107 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23
     have q108 := @Cash.Proof.both ℝ _ q55 q24 q106 q107 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q109 := Cash.Proof.both _ _ _ _ _ _ _ q103 q108 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q110 := Cash.Proof.node q101 q102
     let q111 := Cash.Proof.node q76 q110
     let q112 := Cash.Proof.node q106 q107
     have q113 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q76 q110) (@Cash.Proof.aj ℝ q9 q111 q112)
     let q114 := Cash.Proof.node q111 q112
     have q115 := Cash.Proof.left0 _ _ _ _ _ q113 (@Cash.Proof.aj ℝ q9 q114 q65)
     let q116 := Cash.Proof.node q78 q67
     have q117 := @Cash.Proof.aj ℝ q9 q116 (@Cash.Proof.node Real q9 q114 q65)
     have q118 := Cash.Proof.normSub _ _ _ _ _ q81 (Cash.Proof.normNeg _ _ _ q98 q109) (Cash.Proof.left1 _ _ _ _ _ q115 q117)
     have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q118 e
     have q120 := @Cash.Proof.right0 ℝ _ q106 q107 q55 Cash.Proof.z q107 q104 (@Cash.Proof.azl ℝ q9 q107)
     let q121 := Cash.Proof.node q111 q107
     have q122 := @Cash.Proof.right1 ℝ _ q111 q112 q55 q107 q121 q120 (@Cash.Proof.aj ℝ q9 q111 q107)
     have q123 := Cash.Proof.right0 _ _ _ _ _ q122 (@Cash.Proof.aj ℝ q9 q121 q65)
     let q124 := Cash.Proof.node q50 q78
     let q125 := Cash.Proof.node q49 q67
     have q126 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q50 q78) (@Cash.Proof.aj ℝ q9 q49 q67) (@Cash.Proof.aj ℝ q9 q124 q125)
     have q127 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q124 q125) (@Cash.Proof.node Real q9 q121 q65)
     have q128 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q57 q119 (Cash.Proof.both _ _ _ _ _ _ _ q126 q123 q127)
     have q129 := @Cash.Proof.cLeaf ℝ q9 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q130 := @Cash.Proof.right0 ℝ _ q50 q78 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) Cash.Proof.z q78 q129 (@Cash.Proof.azl ℝ q9 q78)
     have q131 := Cash.Proof.right0 _ _ _ _ _ q130 (@Cash.Proof.aj ℝ q9 q78 q125)
     let q132 := Cash.Proof.node q34 q65
     have q133 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q34 q65) (@Cash.Proof.aj ℝ q9 q121 q132)
     have q134 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q78 q125) (@Cash.Proof.node Real q9 q121 q132)
     have q136 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q82)
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q136 rfl
     let q138 := Cash.Proof.pre q5 (nat_lit 1) q82
     let q139 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q138
     have q140 := Cash.Proof.mulR _ _ _ _ _ _ q137 q72 (@Cash.Proof.aj ℝ q9 q139 q76)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q85 rfl
     have q142 := @Cash.Proof.mulR ℝ _ (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q82) (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q43 q102 q78 (Cash.Proof.node q78 q102) q141 q74 (@Cash.Proof.ajs ℝ q9 q102 q78)
     have q143 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q78 q139) (@Cash.Proof.node Real q9 q76 q102)
     have q144 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q139 q78) (@Cash.Proof.aj ℝ q9 q76 q102) q143
     have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 q43 _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ q9 q5) q38) (@Cash.Proof.ajs ℝ _ q43 _))
       (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q69 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ q82 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q140 q142 q144)
     have q146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ q9 q5) q38) (@Cash.Proof.ajs ℝ _ _ _)
     have q147 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2))))
     have q148 := @Cash.Proof.cLeaf ℝ q9 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @Cash.Proof.ajs ℝ q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q59) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q82)
     have q150 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q147 q148) q149
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 rfl
     let q152 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q64
     have q153 := Cash.Proof.mulR _ _ _ _ _ _ q137 q151 (@Cash.Proof.aj ℝ q9 q139 q152)
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q83 rfl
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
     let q156 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q66
     have q157 := Cash.Proof.mulR _ _ _ _ _ _ q154 q155 (@Cash.Proof.ajs ℝ q9 q88 q156)
     have q158 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q156 q139) (@Cash.Proof.node Real q9 q88 q152)
     have q159 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q139 q156) (@Cash.Proof.ajs ℝ q9 q152 q88) q158
     have q160 := Cash.Proof.normMul _ _ _ _ _ q146 q150 (Cash.Proof.mulL _ _ _ _ _ _ q153 q157 q159)
     have q161 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q162 := @Cash.Proof.both ℝ _ q88 q152 q101 q65 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q161 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q163 := @Cash.Proof.cLeaf ℝ q9 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q164 := @Cash.Proof.cLeaf ℝ q9 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q138
     have q166 := @Cash.Proof.both ℝ _ q156 q139 q67 q165 Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q167 := Cash.Proof.both _ _ _ _ _ _ _ q166 q162 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q168 := @Cash.Proof.right1 ℝ _ q67 q165 q139 Cash.Proof.z q67 q164 (@Cash.Proof.azr ℝ q9 q67)
     have q169 := @Cash.Proof.left1 ℝ _ q78 q139 (Cash.Proof.node q67 q165) q67 q116 q168 (@Cash.Proof.aj ℝ q9 q78 q67)
     have q170 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q102 q101) (@Cash.Proof.aj ℝ q9 q76 q110)
     have q171 := @Cash.Proof.right0 ℝ _ q101 q65 (@Cash.Proof.node Real q9 q76 q102) q111 (@Cash.Proof.node Real q9 q111 q65) q170 (@Cash.Proof.aj ℝ q9 q111 q65)
     have q172 := @Cash.Proof.aj ℝ q9 q116 (@Cash.Proof.node Real q9 q111 q65)
     have q173 := Cash.Proof.normSub _ _ _ _ _ q145 (Cash.Proof.normNeg _ _ _ q160 q167) (Cash.Proof.both _ _ _ _ _ _ _ q169 q171 q172)
     have q174 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q175 := @Cash.Proof.cLeaf ℝ q9 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.cLeaf ℝ q9 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := @Cash.Proof.cLeaf ℝ q9 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q178 := @Cash.Proof.both ℝ _ q101 q102 q88 q90 Cash.Proof.z Cash.Proof.z Cash.Proof.z q176 q177 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q179 := @Cash.Proof.both ℝ _ q76 q110 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.node q88 q90) Cash.Proof.z Cash.Proof.z Cash.Proof.z q175 q178 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q180 := Cash.Proof.both _ _ _ _ _ _ _ q179 q174 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q181 := @Cash.Proof.cLeaf ℝ q9 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q182 := @Cash.Proof.cLeaf ℝ q9 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q183 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     have q184 := @Cash.Proof.both ℝ _ q78 q67 q183 q156 Cash.Proof.z Cash.Proof.z Cash.Proof.z q181 q182 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q185 := Cash.Proof.both _ _ _ _ _ _ _ q184 q180 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q186 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) (Cash.Proof.normNeg _ _ _ q173 q185) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q152 _ _ _ (@Cash.Proof.aj ℝ _ _ q152) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q187 := |q7|
     let q188 := -q7
     have q189 := @And.right (0 ≤ q187) (q7 ≤ q187 ∧ q188 ≤ q187 ∧ (q187 = q7 ∨ q187 = q188)) (@Cash.Rules.abs_rule ℝ q9 q7)
     have q190 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q186 (And.left q189)
     have q191 := @Cash.Proof.left1 ℝ _ q49 q67 q156 Cash.Proof.z q49 q182 (@Cash.Proof.azr ℝ q9 q49)
     have q192 := @Cash.Proof.both ℝ _ q78 q125 q183 q156 Cash.Proof.z q49 q49 q181 q191 (@Cash.Proof.azl ℝ q9 q49)
     have q193 := Cash.Proof.left0 _ _ _ _ _ q179 (@Cash.Proof.azl ℝ q9 q107)
     have q194 := @Cash.Proof.cLeaf ℝ q9 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q195 := @Cash.Proof.both ℝ _ q34 q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q152 Cash.Proof.z Cash.Proof.z Cash.Proof.z q194 q174 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q193 q195 (@Cash.Proof.azr ℝ q9 q107)
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q192 q196 (@Cash.Proof.aj ℝ q9 q49 q107)
     have q200 := fun (q1 : Not (@LE.le Real instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) q2 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) q8)) =>
       have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q29 q32 q35) (Cash.Proof.negLE _ _ _ q1) :); have q135 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36 q128
       (Cash.Proof.both _ _ _ _ _ _ _ q131 q133 q134) :); have q198 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q135 q190 q197 :); have q199 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q198
       (@Cash.Proof.both ℝ _ _ q24 q49 q107 _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ rfl) q105 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q199 :)
     exact Classical.byContradiction q200)
  by_cases high : s 0 ≤ s 1
  · refine ⟨1,s 0 - s 2,s 1 - s 0,by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instNeZeroSucc 2
                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 0))))
                                      have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 2))))
                                      have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q3 (gap r)) (@Cash.Proof.aj ℝ _ _ _)
                                      let q7 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                      have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q9 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                                      have q10 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      let q12 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                        (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                      have q13 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                      have q14 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7) (@Cash.Proof.node Real q3
                                        (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q12) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9))
                                      have q15 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q6 q11) (Cash.Proof.right1 _ _ _ _ _ q13 q14)
                                      have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 h
                                      have q17 := Cash.Proof.normSub _ _ _ _ _ q4 (@Cash.Proof.normNeg ℝ _ _ _ _ q5 q8) (@Cash.Proof.ajs ℝ _ _ _)
                                      have q18 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q19 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      let q21 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12
                                      have q22 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7) q21)
                                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q17 q20) q22
                                      have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (gap r)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                        (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) hg
                                      have q26 := @Cash.Proof.aj ℝ q3 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                      have q27 := @Cash.Proof.aj ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7) (@Cash.Proof.node Real q3 q21
                                        (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9))
                                      have q30 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                        (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                        (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))))) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23
                                        (Cash.Proof.negLE _ _ _ q1) :); have q28 := (Cash.Proof.hadd _ _ _ _ _ q24 q25 (Cash.Proof.left1 _ _ _ _ _ q26 q27) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q28
                                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.both ℝ _ _ _ q21 _ _ _ _ q19 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                                        (Cash.Proof.hfalse q29 :)
                                      exact Classical.byContradiction q30),by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Nat.instNeZeroSucc 2
                                                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                               have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                 (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                                                                               have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                 (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))
                                                                               let q6 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                               have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               let q8 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                               have q9 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8)
                                                                                 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6)
                                                                               have q10 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q5 q7) q9
                                                                               have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q10 high
                                                                               have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q13 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                               have q15 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6)
                                                                                 (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8))
                                                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q14) q15
                                                                               have q19 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub)
                                                                                 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                                 (nat_lit 3))) q2 (nat_lit 1)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                                 (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0))))))) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                 (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q11 q17 q14) :)
                                                                               exact Classical.byContradiction q19),fun t e => ?_⟩
    change _ ≤ |(s 1 - s 0)*(t 1 - t 2) - (s 2 - s 0)*(t 0 - t 2)|
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := gap r
     have q3 := @Nat.instNeZeroSucc 2
     let q4 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))
     let q5 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))
     let q6 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))
     let q7 := @HSub.hSub Real Real Real (@instHSub Real instSub) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real (@instHSub Real instSub) q4 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t
       (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
       (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real
       (@instHSub Real instSub) q6 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
       (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2))))))
     let q8 := |q7|
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q10 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) hg
     let q11 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q12
     let q14 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
     let q15 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q14
     have q16 := @Cash.Proof.ajs ℝ q9 q15 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11)
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q13 q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 high
     have q19 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q11)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
     have q21 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     let q23 := Cash.Proof.pre q2 1 q11
     let q24 := Cash.Proof.pre q2 (nat_lit 1) q14
     let q25 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q24
     have q26 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q23) q25
     have q27 := Cash.Proof.hmul _ _ _ _ _ q10 q18 (Cash.Proof.mulR _ _ _ _ _ _ q20 q22 q26)
     have q28 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ _ q2)) q29
     let q31 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
     have q32 := @Cash.Proof.cLeaf ℝ q9 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) q32
     let q34 := Cash.Proof.pre q2 2 Cash.Proof.eps
     have q35 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q31)
     have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.ajs ℝ _ _ _)
     let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q39 := @Cash.Proof.cLeaf ℝ q9 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q40 := Cash.Proof.pre q6 (nat_lit 1) Cash.Proof.eps
     have q41 := @Cash.Proof.cLeaf ℝ q9 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q43 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
     have q44 := @Cash.Proof.aj ℝ q9 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
     let q45 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q40
     have q46 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q43 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q38)) q45
     have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (Cash.Proof.normNeg _ _ _ q37 q42) (Cash.Proof.right0 _ _ _ _ _ q44 q46)
     have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 h
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
     let q51 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23
     have q52 := @Cash.Proof.ajs ℝ q9 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
     have q53 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q40)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
     let q55 := Cash.Proof.pre q2 (nat_lit 1) q40
     let q56 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q55
     have q57 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q34) q51) q56
     have q58 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q49 q50 q52) q54 q57
     let q60 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q61 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q60)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     let q63 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q64 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q63)
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
     let q66 := Cash.Proof.pre q5 (nat_lit 1) q60
     let q67 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q66
     let q68 := Cash.Proof.pre q5 (nat_lit 1) q63
     let q69 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q68
     have q70 := Cash.Proof.mulR _ _ _ _ _ _ q62 q65 (@Cash.Proof.aj ℝ q9 q67 q69)
     have q71 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q60)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q73 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q63)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
     let q75 := Cash.Proof.pre q4 (nat_lit 1) q60
     let q76 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q75
     let q77 := Cash.Proof.pre q4 (nat_lit 1) q63
     let q78 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q77
     have q79 := Cash.Proof.mulR _ _ _ _ _ _ q72 q74 (@Cash.Proof.ajs ℝ q9 q76 q78)
     have q80 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q78 q67) (@Cash.Proof.node Real q9 q69 q76)
     have q81 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q67 q78) (@Cash.Proof.aj ℝ q9 q69 q76) q80
     have q82 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _))
       (Cash.Proof.mulL _ _ _ _ _ _ q70 q79 q81)
     let q83 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (nat_lit 1)
       (@Cash.Proof.eps Real q9)
     have q84 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q83)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q84 rfl
     let q86 := Cash.Proof.pre q5 (nat_lit 1) q83
     let q87 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q86
     have q88 := Cash.Proof.mulR _ _ _ _ _ _ q62 q85 (@Cash.Proof.aj ℝ q9 q67 q87)
     have q89 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q60)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
     have q91 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q83)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     let q93 := Cash.Proof.pre q6 (nat_lit 1) q60
     let q94 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q93
     let q95 := Cash.Proof.pre q6 (nat_lit 1) q83
     let q96 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q95
     have q97 := Cash.Proof.mulR _ _ _ _ _ _ q90 q92 (@Cash.Proof.ajs ℝ q9 q94 q96)
     have q98 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q96 q67) (@Cash.Proof.node Real q9 q94 q87)
     have q99 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q67 q96) (@Cash.Proof.ajs ℝ q9 q87 q94) q98
     have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q5 _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) q13 (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
       (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ q60 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q88 q97 q99)
     have q101 := @Cash.Proof.cLeaf ℝ q9 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := @Cash.Proof.cLeaf ℝ q9 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q103 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q95
     let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     have q105 := @Cash.Proof.both ℝ _ q96 q67 q103 q104 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q106 := @Cash.Proof.cLeaf ℝ q9 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q107 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q108 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q93
     let q109 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q86
     have q110 := @Cash.Proof.both ℝ _ q94 q87 q108 q109 Cash.Proof.z Cash.Proof.z Cash.Proof.z q106 q107 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q105 q110 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q112 := @Cash.Proof.right1 ℝ _ q103 q104 q67 Cash.Proof.z q103 q102 (@Cash.Proof.azr ℝ q9 q103)
     let q113 := Cash.Proof.node q78 q103
     have q114 := @Cash.Proof.left1 ℝ _ q78 q67 (Cash.Proof.node q103 q104) q103 q113 q112 (@Cash.Proof.aj ℝ q9 q78 q103)
     let q115 := Cash.Proof.node q108 q76
     have q116 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q76 q108) (@Cash.Proof.aj ℝ q9 q69 q115)
     let q117 := Cash.Proof.node q69 q115
     have q118 := Cash.Proof.right0 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q9 q117 q109)
     have q119 := @Cash.Proof.aj ℝ q9 q113 (@Cash.Proof.node Real q9 q117 q109)
     have q120 := Cash.Proof.normSub _ _ _ _ _ q82 (Cash.Proof.normNeg _ _ _ q100 q111) (Cash.Proof.both _ _ _ _ _ _ _ q114 q118 q119)
     have q121 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := @Cash.Proof.cLeaf ℝ q9 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q123 := @Cash.Proof.cLeaf ℝ q9 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q124 := @Cash.Proof.cLeaf ℝ q9 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q125 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q75
     have q126 := @Cash.Proof.both ℝ _ q108 q76 q94 q125 Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q124 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q127 := Cash.Proof.both _ _ _ _ _ _ _ q122 q126 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q121 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q129 := @Cash.Proof.cLeaf ℝ q9 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q130 := @Cash.Proof.cLeaf ℝ q9 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     have q132 := @Cash.Proof.both ℝ _ q78 q103 q131 q96 Cash.Proof.z Cash.Proof.z Cash.Proof.z q129 q130 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q133 := Cash.Proof.both _ _ _ _ _ _ _ q132 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q134 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) (Cash.Proof.normNeg _ _ _ q120 q133) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q87 _ _ _ (@Cash.Proof.aj ℝ _ _ q87) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     let q135 := |q7|
     let q136 := -q7
     have q137 := @And.right (0 ≤ q135) (q7 ≤ q135 ∧ q136 ≤ q135 ∧ (q135 = q7 ∨ q135 = q136)) (@Cash.Rules.abs_rule ℝ q9 q7)
     have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q134 (And.left q137)
     have q139 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0))))
     have q140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normNeg ℝ _ q6 _ q45 (@Cash.Proof.normAtom ℝ q9 q6) q41) (@Cash.Proof.aj ℝ q9 q43 q45)
     have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q143 := @Cash.Proof.mulL ℝ _ q43 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q109 q103 (Cash.Proof.node q103 q109) q141 q142 (@Cash.Proof.ajs ℝ q9 q109 q103)
     have q144 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1))))
     have q145 := Cash.Proof.normMul _ _ _ _ _ q17 q144 (@Cash.Proof.mulL ℝ _ _ q15 _ q69 q78 _ q65 q74 (@Cash.Proof.ajs ℝ _ q69 q78))
     have q146 := @Cash.Proof.aj ℝ q9 q113 (@Cash.Proof.node Real q9 q69 q109)
     have q147 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q103 q78) (@Cash.Proof.ajs ℝ q9 q109 q69) q146
     have q148 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q140 q139 q143) q145 q147
     have q149 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q40)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 rfl
     have q151 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q14)
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
     let q153 := Cash.Proof.node q25 q56
     have q154 := @Cash.Proof.mulL ℝ _ q45 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q56 q25 q153 q150 q152 (@Cash.Proof.ajs ℝ q9 q56 q25)
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 rfl
     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
     let q157 := Cash.Proof.node q94 q125
     have q158 := @Cash.Proof.mulL ℝ _ q45 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) q94 q125 q157 q155 q156 (@Cash.Proof.aj ℝ q9 q94 q125)
     have q159 := Cash.Proof.mulR _ _ _ _ _ _ q158 q154 (@Cash.Proof.aj ℝ q9 q157 q153)
     have q160 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ q140 q17 (@Cash.Proof.both ℝ _ q43 q45 _ q15 _ _ _ q12 (@Cash.Proof.aj ℝ _ q45 q15) (@Cash.Proof.azl ℝ _ _))) (@Cash.Proof.normAdd ℝ _ _ q2 _ _ _
       (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.aj ℝ _ _ _)) q159
     have q161 := @Cash.Proof.cLeaf ℝ q9 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q162 := @Cash.Proof.both ℝ _ q94 q125 q108 q76 Cash.Proof.z Cash.Proof.z Cash.Proof.z q106 q161 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q163 := @Cash.Proof.cLeaf ℝ q9 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q164 := @Cash.Proof.cLeaf ℝ q9 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q165 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q24
     let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q167 := @Cash.Proof.both ℝ _ q25 q56 q165 q166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q162 q167 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q169 := Cash.Proof.node q165 q166
     have q170 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q69 q115) (@Cash.Proof.aj ℝ q9 q117 q169)
     let q171 := Cash.Proof.node q117 q169
     have q172 := Cash.Proof.left0 _ _ _ _ _ q170 (@Cash.Proof.aj ℝ q9 q171 q109)
     have q173 := @Cash.Proof.aj ℝ q9 q113 (@Cash.Proof.node Real q9 q171 q109)
     have q174 := Cash.Proof.normSub _ _ _ _ _ q148 (Cash.Proof.normNeg _ _ _ q160 q168) (Cash.Proof.left1 _ _ _ _ _ q172 q173)
     have q175 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q174 e
     have q176 := @Cash.Proof.cLeaf ℝ q9 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q177 := @Cash.Proof.both ℝ _ q131 q96 q78 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q176 q101 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q178 := @Cash.Proof.cLeaf ℝ q9 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) q157 q69 q115 Cash.Proof.z Cash.Proof.z Cash.Proof.z q178 q162 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q180 := Cash.Proof.right0 _ _ _ _ _ q179 (@Cash.Proof.azl ℝ q9 q169)
     let q181 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q31
     have q182 := Cash.Proof.left1 _ _ _ _ _ q107 (@Cash.Proof.azr ℝ q9 q181)
     have q183 := Cash.Proof.both _ _ _ _ _ _ _ q180 q182 (@Cash.Proof.aj ℝ q9 q169 q181)
     have q184 := @Cash.Proof.azl ℝ q9 (@Cash.Proof.node Real q9 q169 q181)
     have q185 := Cash.Proof.hadd _ _ _ _ _ q138 q175 (Cash.Proof.both _ _ _ _ _ _ _ q177 q183 q184)
     have q186 := @Cash.Proof.right1 ℝ _ q165 q166 q56 Cash.Proof.z q165 q164 (@Cash.Proof.azr ℝ q9 q165)
     have q187 := @Cash.Proof.cLeaf ℝ q9 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q188 := @Cash.Proof.both ℝ _ q56 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q31) q169 q181 q165 Cash.Proof.z q165 q186 q187 (@Cash.Proof.azr ℝ q9 q165)
     have q189 := Cash.Proof.left1 _ _ _ _ _ q188 (@Cash.Proof.aj ℝ q9 q51 q165)
     have q192 := fun (q1 : Not (@LE.le Real instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) q2 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) q8)) =>
       have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q33 q35) (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q36 (Cash.Proof.hmul _ _ _ _ _ q10 q48 q58)
       (@Cash.Proof.both ℝ _ _ _ _ q56 q51 _ _ (@Cash.Proof.right0 ℝ _ _ q51 _ _ q51 (@Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@Cash.Proof.azl ℝ _ q51)) (@Cash.Proof.ajs ℝ _ _ q56) (@Cash.Proof.aj ℝ _ q51 _)) :);
       have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q59 q185 q189 :); have q191 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q190 (@Cash.Proof.both ℝ _ _ q25 q51 q165 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q23 _ _ rfl) q163 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q191 :)
     exact Classical.byContradiction q192)
  refine ⟨2,s 0 - s 1,s 1 - s 2,by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instNeZeroSucc 2
                                    let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                      (nat_lit 3))) q2 (nat_lit 0))))
                                    have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                      (nat_lit 3))) q2 (nat_lit 1))))
                                    let q6 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                      (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                    have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    let q8 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2
                                      (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                    have q9 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8) (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6)
                                    have q10 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q5 q7) q9
                                    have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ high)
                                    have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q13 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                    have q15 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6)
                                      (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8))
                                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q14) q15
                                    have q19 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
                                      (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 0)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
                                      (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))))) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16
                                      (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q11 q17 q14) :)
                                    exact Classical.byContradiction q19),by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Nat.instNeZeroSucc 2
                                                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                             have q4 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                               (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1))))
                                                                             have q5 := @Cash.Proof.normAtom ℝ q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                               (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))
                                                                             let q6 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                               (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                             have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             let q8 := @Cash.Proof.pre Real q3 (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                               (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q3)
                                                                             have q9 := @Cash.Proof.ajs ℝ q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q8)
                                                                               (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6)
                                                                             have q10 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q5 q7) q9
                                                                             have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ low)
                                                                             have q12 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                             have q13 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                             have q15 := @Cash.Proof.azl ℝ q3 (@Cash.Proof.node Real q3 (@Cash.Proof.leaf Real q3 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6)
                                                                               (@Cash.Proof.leaf Real q3 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8))
                                                                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q14) q15
                                                                             have q19 := fun (q1 : Not (@LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@HSub.hSub Real Real Real (@instHSub Real instSub) (s
                                                                               (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                                                               (nat_lit 3))) q2 (nat_lit 1)))) (s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
                                                                               (nat_lit 3) (instOfNatNat (nat_lit 3))) q2 (nat_lit 2))))))) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :);
                                                                               (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q11 q17 q14) :)
                                                                             exact Classical.byContradiction q19),fun t e => ?_⟩
  change _ ≤ |(s 2 - s 1)*(t 1 - t 2) - (s 0 - s 1)*(t 0 - t 2)|
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := gap r
   have q3 := @Nat.instNeZeroSucc 2
   let q4 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))
   let q5 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))
   let q6 := s (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))
   let q7 := @HSub.hSub Real Real Real (@instHSub Real instSub) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real (@instHSub Real instSub) q4 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t
     (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3)
     (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HSub.hSub Real Real Real
     (@instHSub Real instSub) q6 q5) (@HSub.hSub Real Real Real (@instHSub Real instSub) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3)
     (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2))))))
   let q8 := |q7|
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q10 := @Cash.Proof.certify _ q9 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.azr ℝ _ _)) hg
   have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.ajs ℝ _ _ _)
   let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q14 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q13 q15 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q17 := Cash.Proof.pre q6 (nat_lit 1) Cash.Proof.eps
   let q18 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
   have q19 := @Cash.Proof.aj ℝ q9 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   let q20 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q14
   have q21 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q18 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q12)) q20
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) (Cash.Proof.normNeg _ _ _ q11 q16) (Cash.Proof.right0 _ _ _ _ _ q19 q21)
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 h
   have q24 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q26 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q17)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   let q28 := Cash.Proof.pre q2 (nat_lit 1) q17
   let q29 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q28
   let q30 := Cash.Proof.pre q2 2 Cash.Proof.eps
   have q31 := @Cash.Proof.ajs ℝ q9 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
   have q32 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q14)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   let q34 := Cash.Proof.pre q2 (nat_lit 1) q14
   let q35 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q34
   have q36 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q30) q29) q35
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q27 q25 q31) q33 q36
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q39 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q9 q2)) q38
   let q40 := Cash.Proof.pre q8 (nat_lit 1) Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf ℝ q9 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) q41
   have q43 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q40)
   have q45 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0))))
   let q46 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 0)))) (nat_lit 1)
     (@Cash.Proof.eps Real q9)
   have q47 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q46)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
   let q51 := Cash.Proof.pre q6 (nat_lit 1) q46
   let q52 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q51
   let q53 := Cash.Proof.pre q5 (nat_lit 1) q46
   let q54 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q53
   have q55 := Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@Cash.Proof.ajs ℝ q9 q52 q54)
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q5 q18 _ _ (@Cash.Proof.normAtom ℝ q9 q6) (@Cash.Proof.normNeg ℝ _ q5 _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@Cash.Proof.aj ℝ _ q18 _)) q45 q55
   have q57 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1))))
   let q58 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 1)))) (nat_lit 1)
     (@Cash.Proof.eps Real q9)
   have q59 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q58)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
   have q61 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q58)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
   let q63 := Cash.Proof.pre q5 (nat_lit 1) q58
   let q64 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q63
   let q65 := Cash.Proof.pre q4 (nat_lit 1) q58
   let q66 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q65
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q60 q62 (@Cash.Proof.ajs ℝ q9 q64 q66)
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q5 q4 _ q20 _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ q4 _ q20 (@Cash.Proof.normAtom ℝ q9 q4) q15) (@Cash.Proof.aj ℝ _ _ q20)) q57 q67
   have q69 := Cash.Proof.normAdd _ _ _ _ _ q56 q68 (@Cash.Proof.left0 ℝ _ q54 q52 _ _ _ (@Cash.Proof.ajs ℝ _ q54 _) (@Cash.Proof.aj ℝ _ _ q52))
   let q70 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
   have q71 := @Cash.Proof.cLeaf ℝ q9 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) q71
   have q73 := @Cash.Proof.aj ℝ q9 q18 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q70)
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q6) q72 q73
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q5) (@Cash.Proof.normNeg ℝ _ q4 _ q20 (@Cash.Proof.normAtom ℝ q9 q4) q15) (@Cash.Proof.aj ℝ _ _ q20)
   have q76 := @Cash.Proof.cLeaf ℝ q9 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q77 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q20 (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q70) Cash.Proof.z q20 q76 (@Cash.Proof.azl ℝ q9 q20)
   have q78 := Cash.Proof.left1 _ _ _ _ _ q77 (@Cash.Proof.aj ℝ q9 q18 q20)
   have q79 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q17)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   let q81 := @Cash.Proof.pre Real q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2)))) (nat_lit 1)
     (@Cash.Proof.eps Real q9)
   have q82 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q81)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   let q84 := Cash.Proof.pre q6 (nat_lit 1) q81
   let q85 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q84
   have q86 := Cash.Proof.mulR _ _ _ _ _ _ q83 q80 (@Cash.Proof.ajs ℝ q9 q85 q29)
   have q87 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q14)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
   have q89 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q81)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   let q91 := Cash.Proof.pre q4 (nat_lit 1) q81
   let q92 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q91
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q90 q88 (@Cash.Proof.aj ℝ q9 q92 q35)
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ q86 q93 (@Cash.Proof.aj ℝ _ _ _)
   have q95 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q74 q75 q78) (@Cash.Proof.normAdd ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.aj ℝ _ _ _)) q94
   have q96 := @Cash.Proof.cLeaf ℝ q9 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q9 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q98 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q28
   let q99 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q84
   have q100 := @Cash.Proof.both ℝ _ q29 q85 q98 q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q101 := @Cash.Proof.cLeaf ℝ q9 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.cLeaf ℝ q9 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q103 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q34
   have q104 := @Cash.Proof.both ℝ _ q92 q35 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q102 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q100 q104 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q106 := Cash.Proof.node q98 q54
   have q107 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q54 q98) (@Cash.Proof.aj ℝ q9 q106 q99)
   let q108 := Cash.Proof.node q66 q64
   let q109 := Cash.Proof.node q106 q99
   have q110 := Cash.Proof.left1 _ _ _ _ _ q107 (@Cash.Proof.aj ℝ q9 q108 q109)
   let q111 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q91) q103
   have q112 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q108 q109) (@Cash.Proof.node Real q9 q111 q52)
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q110 (@Cash.Proof.ajs ℝ q9 q52 q111) q112
   have q114 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q95 q105) q113
   have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q114 e
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   have q117 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q81)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q119 := Cash.Proof.pre q5 (nat_lit 1) q81
   let q120 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q119
   have q121 := Cash.Proof.mulL _ _ _ _ _ _ q118 q116 (@Cash.Proof.aj ℝ q9 q120 q92)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 rfl
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   let q124 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q63
   let q125 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q65
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.ajs ℝ q9 q124 q125)
   let q127 := Cash.Proof.node q125 q124
   have q128 := @Cash.Proof.ajs ℝ q9 (@Cash.Proof.node Real q9 q120 q92) q127
   have q129 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q5 _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q72 (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q57 (@Cash.Proof.normNeg ℝ _ _ _ _
     (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ q81 _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q121 q126 q128)
   have q130 := @Cash.Proof.normAtom ℝ q9 (t (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) q3 (nat_lit 2))))
   have q131 := @Cash.Proof.cLeaf ℝ q9 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.ajs ℝ q9 (@Cash.Proof.leaf Real q9 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q46) (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q81)
   have q133 := Cash.Proof.normSub _ _ _ _ _ q45 (Cash.Proof.normNeg _ _ _ q130 q131) q132
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q82 rfl
   have q135 := @Cash.Proof.mulR ℝ _ (@Cash.Proof.leaf Real q9 { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q81) (@Cash.Proof.leaf Real q9 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q46) q18 q99 q52
     (Cash.Proof.node q99 q52) q134 q48 (@Cash.Proof.aj ℝ q9 q99 q52)
   have q136 := Cash.Proof.mulR _ _ _ _ _ _ q118 q50 (@Cash.Proof.ajs ℝ q9 q120 q54)
   have q137 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q54 q99) (@Cash.Proof.node Real q9 q120 q52)
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q99 q54) (@Cash.Proof.ajs ℝ q9 q52 q120) q137
   have q139 := Cash.Proof.normMul _ _ _ _ _ q74 q133 (Cash.Proof.mulL _ _ _ _ _ _ q135 q136 q138)
   have q140 := @Cash.Proof.cLeaf ℝ q9 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.cLeaf ℝ q9 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.both ℝ _ q54 q99 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) q85 Cash.Proof.z Cash.Proof.z Cash.Proof.z q140 q141 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q143 := @Cash.Proof.cLeaf ℝ q9 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf ℝ q9 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q145 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q51
   have q146 := @Cash.Proof.both ℝ _ q120 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q119) q145 Cash.Proof.z Cash.Proof.z Cash.Proof.z q143 q144 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q142 q146 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q148 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q53) q85
   have q149 := @Cash.Proof.left0 ℝ _ q120 q92 (Cash.Proof.leaf ⟨0, 1, 0⟩ q119) Cash.Proof.z q92 q143 (@Cash.Proof.azl ℝ q9 q92)
   have q150 := Cash.Proof.right0 _ _ _ _ _ q149 (@Cash.Proof.aj ℝ q9 q92 q145)
   have q151 := @Cash.Proof.aj ℝ q9 (@Cash.Proof.node Real q9 q127 q148) (@Cash.Proof.node Real q9 q92 q145)
   have q152 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q127 q148) q150 q151
   have q153 := Cash.Proof.normSub _ _ _ _ _ q129 (Cash.Proof.normNeg _ _ _ q139 q147) q152
   have q154 := @Cash.Proof.cLeaf ℝ q9 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.cLeaf ℝ q9 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q156 := @Cash.Proof.both ℝ _ q125 q124 q66 q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q154 q155 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q157 := @Cash.Proof.cLeaf ℝ q9 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) q85 q54 q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q157 q97 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q156 q158 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q160 := @Cash.Proof.cLeaf ℝ q9 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @Cash.Proof.both ℝ _ q92 q145 (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) q52 Cash.Proof.z Cash.Proof.z Cash.Proof.z q101 q160 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ q159 q161 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q163 := @Cash.Proof.cLeaf ℝ q9 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf ℝ q9 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := @Cash.Proof.both ℝ _ q66 q64 q125 q124 Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q164 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q166 := @Cash.Proof.both ℝ _ q108 (@Cash.Proof.node Real q9 q54 q99) q127 q148 Cash.Proof.z Cash.Proof.z Cash.Proof.z q165 q142 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q167 := @Cash.Proof.cLeaf ℝ q9 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) q52 q92 q145 Cash.Proof.z Cash.Proof.z Cash.Proof.z q167 q144 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q169 := Cash.Proof.both _ _ _ _ _ _ _ q166 q168 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q170 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q153 q162) q169
   have q171 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q8) q170 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q92 q145 _ _ _ (@Cash.Proof.aj ℝ _ _ q145) (@Cash.Proof.aj ℝ _ q92 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q172 := @And.right (0 ≤ |q7|) (q7 ≤ |q7| ∧ -q7 ≤ |q7| ∧ (|q7| = q7 ∨ |q7| = -q7)) (@Cash.Rules.abs_rule ℝ q9 q7)
   have q173 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q171 (And.left (And.right q172))
   have q174 := @Cash.Proof.left1 ℝ _ q98 q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) Cash.Proof.z q98 q140 (@Cash.Proof.azr ℝ q9 q98)
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q174 q141 (@Cash.Proof.azr ℝ q9 q98)
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q165 q175 (@Cash.Proof.azl ℝ q9 q98)
   have q177 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) q103 q92 Cash.Proof.z q103 q167 (@Cash.Proof.azl ℝ q9 q103)
   let q178 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q40
   have q179 := Cash.Proof.right1 _ _ _ _ _ q144 (@Cash.Proof.azr ℝ q9 q178)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q177 q179 (@Cash.Proof.aj ℝ q9 q103 q178)
   have q181 := @Cash.Proof.aj ℝ q9 q98 (@Cash.Proof.node Real q9 q103 q178)
   have q182 := Cash.Proof.hadd _ _ _ _ _ q115 q173 (Cash.Proof.both _ _ _ _ _ _ _ q176 q180 q181)
   have q185 := fun (q1 : Not (@LE.le Real instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) q2 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) q8)) =>
     have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q42 q43) (Cash.Proof.negLE _ _ _ q1) :); have q183 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q44 q182
     (@Cash.Proof.both ℝ _ _ _ q98 _ _ q103 _ (@Cash.Proof.aj ℝ _ _ q98) (@Cash.Proof.right1 ℝ _ q103 q178 _ _ q103 (@Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@Cash.Proof.azr ℝ _ q103)) (@Cash.Proof.aj ℝ _ _ q103)) :);
     have q184 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q10 q23 q37) q183 (@Cash.Proof.both ℝ _ _ q35 _ q103 _ _ _ (@Cash.Proof.both ℝ _ _ q29 _ q98 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) q96 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) q102 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q184 :)
   exact Classical.byContradiction q185)

/-- Two stencils with joint nondegeneracy. -/
structure Triangle (r : Resolution) where
  left : r.Stencil 0
  right : r.Stencil 1
  sep : r.gap^2 ≤ |det left.s right.s|

namespace Triangle

variable (t : r.Triangle)

def Fits (w : Watch K Ω) (x : Trio (Ω → K)) :=
  t.left.Near (2*r.eta) w x ∧ t.right.Near (2*r.eta) w x

lemma diff : t.left.l.axis ≠ t.right.l.axis := by
  rw [t.left.axis_eq, t.right.axis_eq]
  decide

lemma compat : t.left.l.Compatible t.right.l := .diff t.diff

lemma left_axis : t.left.l.axis ≠ spindle := by rw [t.left.axis_eq]; decide

lemma right_axis : t.right.l.axis ≠ spindle := by rw [t.right.axis_eq]; decide

end Triangle

/-- A term in the triangle decomposition. -/
structure Tile (r : Resolution) (K Ω : Type) [Field K] where
  t : r.Triangle
  x : Trio (Ω → K)
  int j : Integer (10^25*r.p) (x j)
  raw : Trio Cuts
  length_raw j : (raw j).length = 4

structure Tile.Sound (e : r.Tile K Ω) (w : Watch K Ω) (v : Ω → K) : Prop where
  read_raw j : w.Reads (e.raw j) v (e.x j)
  left : e.t.left.Near r.eta w e.x
  right : e.t.right.Near r.eta w e.x

lemma Tile.Sound.fits {e : r.Tile K Ω} {w v} (h : e.Sound w v) :
    e.t.Fits w e.x :=
  ⟨fun i => (h.left i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                   (@Cash.Proof.azr ℝ _ _)) (eta_pos r)
                                 let q5 := Cash.Proof.pre (eta r) 1 Cash.Proof.eps
                                 have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q3 (eta r)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q6
                                 have q8 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (eta r)) q7 q8
                                 have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q13 := fun (q1 : ¬eta r ≤ 2 * eta r) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q10 q11) :)
                                 exact Classical.byContradiction q13)),
    fun i => (h.right i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (eta_pos r)
                                   let q5 := Cash.Proof.pre (eta r) 1 Cash.Proof.eps
                                   have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q3 (eta r)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q6
                                   have q8 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (eta r)) q7 q8
                                   have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q13 := fun (q1 : ¬eta r ≤ 2 * eta r) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q10 q11) :)
                                   exact Classical.byContradiction q13))⟩

def Stencil.shift {axis} (c : r.Stencil axis) (j : Fin 3) : r.Stencil axis :=
  { c with s := c.s.shift j, bound := fun _ => c.bound _ }

abbrev Index (r : Resolution) := r.RowIndex × r.RowIndex

lemma index_size : Fintype.card r.Index ≤ exp (2*10^11*r.p) := by
  rw [Fintype.card_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Fintype.card (RowIndex r)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q5 := 2 * 10 ^ 11 * r.p
   let q6 := rexp q5
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 : ℝ := Nat.cast q2
   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 2 Cash.Proof.eps)
   have q12 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   let q14 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
   have q15 := @Cash.Proof.aLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q16 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q17 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q19 := Cash.Proof.left1 _ _ _ _ _ q16 (@Cash.Proof.azr ℝ q7 q18)
   have q20 := @Cash.L.sqLinked _ q7 _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q13 q15 q19
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q17) (@Eq.refl Bool true)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) (@Eq.refl Bool true)
   have q23 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.leaf ⟨2, 0, 0⟩ q14)
   have q24 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q20)) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
   have q25 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q28 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q26) q27
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q30 := Cash.Proof.powSucc _ _ _ _ _ q28 (@Cash.Proof.normNat ℝ q7 10) q29
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q31) (@Cash.Proof.normNat ℝ q7 10) q32
   let q34 := Cash.Proof.pre r.p 1 Cash.Proof.eps
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q34) rfl
   have q36 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q7 r.p) q35
   let q37 := rexp (10 ^ 11 * r.p)
   let q38 := log q37
   let q39 := Cash.Proof.pre q38 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q38) q40
   let q42 := Cash.Proof.leaf ⟨100000000000, 0, 0⟩ q34
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q44 := Cash.Proof.normSub _ _ _ _ _ q36 q41 (@Cash.Proof.ajs ℝ q7 q42 q43)
   have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 (And.right (Cash.L.Rules.exp (10 ^ 11 * r.p)))
   have q46 := @Cash.Proof.cLeaf ℝ q7 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q49 := Cash.Proof.leaf ⟨0, 100000000000, 0⟩ q34
   have q50 := @Cash.Proof.both ℝ _ q43 q42 q48 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q51 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q48 q49) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q50 (Cash.L.packD _ _ q45))
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) (@Eq.refl Bool true)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000000, 0⟩) (⟨0, 2, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q34) rfl
   let q54 := Cash.Proof.leaf ⟨200000000000, 0, 0⟩ q34
   have q55 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q39) q54
   have q56 := Cash.Proof.heqMul _ _ _ q51 (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q55)
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q59 := Cash.Proof.node q48 q58
   have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q61 (@Cash.Proof.azr ℝ q7 q10)
   have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (@Cash.Rules.natNonneg ℝ q7 q2)
   let q65 := log q6
   have q66 := @And.left (0 < q6) (q65 = q5) (Cash.L.Rules.exp q5)
   have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) q66
   have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) (@Cash.Proof.normAtom ℝ q7 q8) q13
   let q69 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q70 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q70
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   have q73 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castNatMul ℝ q7 q2 q2) q68) q71 (@Cash.Proof.aj ℝ q7 q11 q72)
   have q75 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.normAtom ℝ q7 q65)
   have q76 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q77 := @Cash.Proof.left1 ℝ _ q11 q72 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) Cash.Proof.z q11 q76 (@Cash.Proof.azr ℝ q7 q11)
   let q78 := Cash.Proof.pre q65 1 Cash.Proof.eps
   have q79 := @Cash.Proof.cLeaf ℝ q7 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := Cash.Proof.left1 _ _ _ _ _ q79 (@Cash.Proof.azr ℝ q7 q18)
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   let q82 := Cash.Proof.node q18 q81
   have q87 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q89 := @Cash.Proof.normNeg ℝ _ q8 q10 q88 (@Cash.Proof.normAtom ℝ q7 q8) q87
   let q90 := Cash.Proof.pre q37 1 Cash.Proof.eps
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q37) q89 (@Cash.Proof.aj ℝ q7 q91 q88)
   have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 (row_size r)
   have q94 := @Cash.Proof.cLeaf ℝ q7 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   have q97 := @Cash.Proof.both ℝ _ q91 q88 q96 q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q94 q95 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q98 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q37) (@Cash.Proof.normAtom ℝ q7 q38)
   have q99 := @Cash.Proof.cLeaf ℝ q7 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.left0 ℝ _ q96 q10 q91 Cash.Proof.z q10 q99 (@Cash.Proof.azl ℝ q7 q10)
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q102 := Cash.Proof.left0 _ _ _ _ _ q46 (@Cash.Proof.azl ℝ q7 q101)
   have q103 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.both ℝ _ q48 q58 q43 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q40 q103 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q39) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q14) rfl
   have q111 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 2, 0⟩ q14)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨100000000000, 0, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) q33 q117
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨200000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q34) rfl
   have q120 := Cash.Proof.normMul _ _ _ _ _ q118 (@Cash.Proof.normAtom ℝ q7 r.p) q119
   have q121 := @Cash.Proof.cLeaf ℝ q7 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q65) q121
   have q123 := Cash.Proof.normSub _ _ _ _ _ q120 q122 (@Cash.Proof.ajs ℝ q7 q54 q81)
   have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q123 (And.right (Cash.L.Rules.exp q5))
   have q125 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨200000000000, 0, 0⟩) (⟨0, 200000000000, 0⟩) rfl
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q79 q125 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q127 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.leaf ⟨0, 200000000000, 0⟩ q34)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q126 (Cash.L.packD _ _ q124))
   have q132 := fun (q1 : ¬Nat.cast (q2 * q2) ≤ q6) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ q1) :); have q84 := (fun (q64 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q75 q77 q80 _ 1 1 _ q64 (Cash.L.packD _ _ q67) (Cash.L.packD _ _ q74) (@Cash.L.topD ℝ q7 q82) (@Eq.refl Bool true) :); have q86 := (fun (q60 : Cash.L.D q10 6) =>
     Cash.L.Product.conflict _ _ _ q13 _ 5 _ q60 (Cash.L.packD _ _ q63) (Cash.L.refute _ _ q84) rfl :); have q107 := (fun (q57 : Cash.L.D q59 2) => have q105 := (@Cash.L.negD ℝ _ q59 (Cash.Proof.node q43 q101) 2 q104 q57 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q10) q98 q100 q102 _ _ 6 1 (Cash.L.refute _ _ q86) (@Cash.L.topD ℝ q7 q91) (Cash.L.negD _ _ 5 q97 (Cash.L.packD _ _ q93)) q105
     (@Eq.refl Bool true) :) :); have q108 := (@Cash.L.unpackD ℝ q7 q59 Cash.Proof.Kind.ge (Cash.L.refute _ _ q107) :); have q112 := (Cash.Proof.hmul _ _ _ _ _ q108 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q111) :); have q115 := (fun (q113 : Cash.L.D q82 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q75 q77 q80 _ 1 1 _ (@Cash.L.topD ℝ q7 q11)
     (Cash.L.packD _ _ q67) (Cash.L.packD _ _ q74) q113 rfl :); have q116 := (@Cash.L.unpackD ℝ q7 q82 Cash.Proof.Kind.gt (Cash.L.refute _ _ q115) :); have q128 := (Cash.Proof.hadd _ _ _ _ _ q116 q127 (@Cash.Proof.left1 ℝ _ q18 q81 _ _ _
     (@Cash.Proof.right0 ℝ _ _ _ q81 _ _ q79 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q18 _)) :); have q129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q112 q128 (@Cash.Proof.both ℝ _ _ _ q18 _ _ _ _
     (@Cash.Proof.ajs ℝ _ _ q18) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q129 (@Cash.Proof.both ℝ _ _ q54 _ _ q18 _ _ (@Cash.Proof.right1 ℝ _ q18 _ _ _ q18
     (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q7 q18)) (@Cash.Proof.right1 ℝ _ _ _ q54 _ _ q125 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q18 _)) :);
     have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q130 (@Cash.Proof.both ℝ _ _ _ q18 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q17 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q131 :)
   exact Classical.byContradiction q132)

variable (G : Game K) [G.Live]

/-- Separate the second coordinate. -/
lemma second {c : r.Row K G.Ω 0} (hc : c.Spec 1 0 (10^6*(10^11*r.p)) 2) :
    G.Get (10^18*r.p) (fun U => ∃ e : r.RowIndex → r.Tile K G.Ω,
      Total c.x (fun i => (e i).x) ∧
      ∀ w ∈ U, ∀ v, c.Sound w (fun _ => v) → r.Prepared 1 (w.e v) →
        ∀ i, (e i).Sound w v) := by
  have hr := r.big
  obtain ⟨k,a,b,ha,hb,pick⟩ := pick (r := r) (s := c.s) (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             have q2 := @Nat.instNeZeroSucc 6
                                                             have q3 := @Nat.instNeZeroSucc 2
                                                             let q4 := @Stencil.s r (@OfNat.ofNat Axis 0 _) c.toStencil (@OfNat.ofNat (Fin 3) 2 _)
                                                             let q5 := @Stencil.s r (@OfNat.ofNat Axis 0 _) c.toStencil (@OfNat.ofNat (Fin 3) 0 _)
                                                             let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                             let q7 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
                                                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) (@Eq.refl Bool true)
                                                             have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 q5) q8
                                                             have q10 := @Cash.Proof.normAtom ℝ q6 (@Stencil.s r (@OfNat.ofNat Axis 0 _) c.toStencil (@OfNat.ofNat (Fin 3) 1 _))
                                                             have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q10 (@Cash.Proof.mzl ℝ _ _)
                                                             have q12 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                                             have q13 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                             have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normZero ℝ q6) q13
                                                             have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (gap r)) (@Cash.Proof.ajs ℝ _ _ _)
                                                             let q16 := Cash.Proof.pre (gap r) 1 Cash.Proof.eps
                                                             have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q16) rfl
                                                             let q18 := Cash.Proof.pre q4 (nat_lit 1) Cash.Proof.eps
                                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q18) (@Eq.refl Bool true)
                                                             let q20 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q18
                                                             have q21 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q20
                                                             have q22 := Cash.Proof.normMul _ _ _ _ _ q14 q15 (Cash.Proof.mulR _ _ _ _ _ _ q17 q19 q21)
                                                             have q23 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q24 := @Cash.Proof.cLeaf ℝ q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q25 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) Cash.Proof.z Cash.Proof.z Cash.Proof.z q23 q24
                                                               (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                             have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ q6 _ _ _ _ _ q9 q11 q12) (Cash.Proof.normNeg _ _ _ q22 q25) (@Cash.Proof.ajs ℝ _ _ _)
                                                             have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (@Row.Spec.separation K _ _ r _ c _ _ _ _ hc)
                                                             have q28 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q29 := @Cash.Proof.normNeg ℝ _ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (@Cash.Proof.normAtom ℝ q6 q5) q28
                                                             have q30 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                             have q33 := fun (q1 : ¬q4 + gap r ≤ q5) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q29 q30) (Cash.Proof.negLE _ _ _ q1) :);
                                                               have q32 := (Cash.Proof.hadd _ _ _ _ _ q27 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ q20 _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
                                                               (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q28 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q32 :)
                                                             exact Classical.byContradiction q33))
  refine (separate G r (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                            let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                            let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                            have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                            have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                            have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                            have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q15 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) q14
                            have q16 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q17 := Cash.Proof.powSucc _ _ _ _ _ q15 (@Cash.Proof.normNat ℝ q3 10) q16
                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                            have q20 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q17 q18) (@Cash.Proof.normAtom ℝ q3 r.p) q19
                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q22 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q23 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q21) (@Cash.Proof.normNat ℝ q3 10) q22
                            have q24 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                            have q26 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q23 q24) (@Cash.Proof.normAtom ℝ q3 r.p) q25
                            have q27 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1000000000000000000, 0, 0⟩) (⟨0, 1000000000000000000, 0⟩) rfl
                            have q28 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨10000000000, 0, 0⟩) (⟨0, 1000000000000000000, 0⟩) (⟨0, 999999990000000000, 0⟩) rfl
                            have q29 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q26 q27) q28
                            have q31 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999989999999999⟩) rfl
                            have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 999999990000000000, 0⟩) (⟨1, 0, 999999989999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                            have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                            have q35 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                            have q36 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                            have q39 := fun (q1 : ¬10 ^ 10 * r.p ≤ 10 ^ 18 * r.p) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                              have q34 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.hmul _ _ _ _ _ q30 q31 q32) q33 :); have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q34 q37 :);
                              (Cash.Proof.hfalse q38 :)
                            exact Classical.byContradiction q39)) (X := c.x.shift k)
    (fun j => (hc.int (k+j)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                       let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                       have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                       have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                       have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                       have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q14 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) (@Cash.Proof.normNat ℝ q3 10) q14
                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q17 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q18 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) q17
                                       have q19 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q20 := Cash.Proof.powSucc _ _ _ _ _ q18 (@Cash.Proof.normNat ℝ q3 10) q19
                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q22 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q23 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q21) (@Cash.Proof.normNat ℝ q3 10) q22
                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                       have q25 := Cash.Proof.normMul _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q3 r.p) q24
                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨100000000000, 0, 0⟩) (⟨100000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                       have q27 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q25 q26
                                       have q28 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q29 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q30 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q28) (@Cash.Proof.normNat ℝ q3 10) q29
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                       have q32 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                       have q33 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q31) (@Cash.Proof.normAtom ℝ q3 r.p) q32
                                       have q34 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1000000000000000000, 0, 0⟩) (⟨0, 1000000000000000000, 0⟩) rfl
                                       have q35 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨100000000000000000, 0, 0⟩) (⟨0, 1000000000000000000, 0⟩) (⟨0, 900000000000000000, 0⟩) rfl
                                       have q36 := Cash.Proof.normSub _ _ _ _ _ q27 (Cash.Proof.normNeg _ _ _ q33 q34) q35
                                       have q38 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 899999999999999999⟩) rfl
                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 900000000000000000, 0⟩) (⟨1, 0, 899999999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                       have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                       have q42 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                       have q43 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                       have q46 := fun (q1 : ¬10 ^ 6 * (10 ^ 11 * r.p) ≤ 10 ^ 18 * r.p) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                         have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.hmul _ _ _ _ _ q37 q38 q39) q40 :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q41 q44 :);
                                         (Cash.Proof.hfalse q45 :)
                                       exact Classical.byContradiction q46))) 1 ha hb).map ?_
  rintro U ⟨d,total,hd,h⟩
  let f := c.shift k
  let e (i : r.RowIndex) : r.Tile K G.Ω :=
    { t := ⟨f, (d i).toStencil, pick _ (hd i).separation⟩
      x := (d i).x
      int := fun j => ((hd i).int j).mono (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                               let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                               let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                               have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                               have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                               have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                               have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                               have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                               have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q14 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) (@Cash.Proof.normNat ℝ q3 10) q14
                                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q17 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q18 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) q17
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q20 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q21 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q19) (@Cash.Proof.normNat ℝ q3 10) q20
                                               have q22 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q23 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                               have q24 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q21 q22) (@Cash.Proof.normAtom ℝ q3 r.p) q23
                                               have q25 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (⟨1000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                               have q26 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q24 q25
                                               have q27 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q28 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q27
                                               have q29 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q30 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                               have q31 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q29) (@Cash.Proof.normNat ℝ q3 10) q30
                                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨10000000000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                               have q33 := Cash.Proof.normMul _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ q3 r.p) q32
                                               have q34 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨10000000000000000000000000, 0, 0⟩) (⟨0, 10000000000000000000000000, 0⟩) rfl
                                               have q35 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1000000000000000000000000, 0, 0⟩) (⟨0, 10000000000000000000000000, 0⟩) (⟨0, 9000000000000000000000000, 0⟩) rfl
                                               have q36 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q33 q34) q35
                                               have q38 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 8999999999999999999999999⟩) rfl
                                               have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 9000000000000000000000000, 0⟩) (⟨1, 0, 8999999999999999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                               have q40 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                               have q42 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                               have q43 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                               have q46 := fun (q1 : ¬10 ^ 6 * (10 ^ 18 * r.p) ≤ 10 ^ 25 * r.p) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                 have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.hmul _ _ _ _ _ q37 q38 q39) q40 :);
                                                 have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q41 q44 :); (Cash.Proof.hfalse q45 :)
                                               exact Classical.byContradiction q46))
      raw := fun j => (c.cut (k+j)).thenDo ((d i).cut j)
      length_raw := by simp [Cuts.length,hc.length,(hd i).length] }

  refine ⟨e, fun w n p => (total w n p).trans (w.tri_shift n p c.x k), ?_⟩
  intro w hw v g prep i
  have h' := h w hw (fun j =>
    prep.take (g.read (k+j)) (c.over _) (by decide)) i
  refine ⟨fun j => (g.read (k+j)).chain (h'.read j),fun j => ?_,h'.near⟩
  have hl : c.l.axis ≠ 1 := by rw [c.axis_eq]; decide
  exact ⟨(h'.read j).mark ((d i).over j) hl (g.near (k+j)).lo,
    (h'.read j).mark ((d i).over j) (l := -c.l) hl (g.near (k+j)).hi⟩

set_option maxHeartbeats 4000000 in
/-- Decompose the triform on a small signal into terms,
each labelled by a separated triangle. -/
theorem decompose (r : Resolution) {v : G.Signal} (hv : Integer r.p v) :
    G.Get (r.p+1) (fun U => ∃ e : r.Index → r.Tile K G.Ω,
      Total (fun _ => v) (fun i => (e i).x) ∧
      ∀ w ∈ U, ∀ i, (e i).Sound w v) := by
  have hr := r.big
  refine ((G.prepare hv 0).both (G.prepare hv 1) (c := r.p+1+1) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                     let q4 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                     have q5 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                     have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (@Cash.Proof.normOne ℝ q3) q5
                                                                     have q7 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                     have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                     have q9 := Cash.Proof.normAdd _ _ _ _ _ q6 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q7 q8)
                                                                     have q10 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                     have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                     have q12 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q10 q11)
                                                                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 r.p) q13
                                                                     have q15 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                     have q16 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                     have q18 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q14 q15) (Cash.Proof.left1 _ _ _ _ _ q16 q17)
                                                                     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29, 0, 0⟩) (⟨29, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                     have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨29, 0, 0⟩) rfl) q20
                                                                     have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q22
                                                                     have q24 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q23 q24
                                                                     have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 hr
                                                                     have q27 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨29, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                     have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                     have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q26 (Cash.Proof.right0 _ _ _ _ _ q27 q28)
                                                                     have q30 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                     have q31 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                     have q34 := fun (q1 : ¬r.p + 1 + 1 + 1 ≤ 2 * r.p) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                       have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q29 q32 :); (Cash.Proof.hfalse q33 :)
                                                                     exact Classical.byContradiction q34)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                                let q4 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                                                have q5 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                                have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (@Cash.Proof.normOne ℝ q3) q5
                                                                                                                have q7 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                                have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                                                have q9 := Cash.Proof.normAdd _ _ _ _ _ q6 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q7 q8)
                                                                                                                have q10 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                                                have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                                                have q12 := Cash.Proof.normAdd _ _ _ _ _ q9 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q10 q11)
                                                                                                                have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                                                                have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 r.p) q13
                                                                                                                have q15 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                                have q16 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                                                have q18 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q14 q15) (Cash.Proof.left1 _ _ _ _ _ q16 q17)
                                                                                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29, 0, 0⟩) (⟨29, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                                have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨29, 0, 0⟩) rfl) q20
                                                                                                                have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                                have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q22
                                                                                                                have q24 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                                have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q23 q24
                                                                                                                have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 hr
                                                                                                                have q27 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨29, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                                have q28 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                                                have q29 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q26 (Cash.Proof.right0 _ _ _ _ _ q27 q28)
                                                                                                                have q30 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                                have q31 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                                have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                                have q34 := fun (q1 : ¬r.p + 1 + 1 + 1 ≤ 2 * r.p) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18
                                                                                                                  (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q29 q32 :);
                                                                                                                  (Cash.Proof.hfalse q33 :)
                                                                                                                exact Classical.byContradiction q34))).bind le_rfl ?_
  rintro U ⟨p0,p1⟩
  refine (separate G r (q := 10^11*r.p) (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                             have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                                             let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                             have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                             have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                                             have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                                             have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                             have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q14 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q15 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) q14
                                             have q16 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q17 := Cash.Proof.powSucc _ _ _ _ _ q15 (@Cash.Proof.normNat ℝ q3 10) q16
                                             have q18 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q19 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                             have q20 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q17 q18) (@Cash.Proof.normAtom ℝ q3 r.p) q19
                                             have q21 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
                                             have q22 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                             have q23 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q17 q18) (@Cash.Proof.normNat ℝ q3 10) q22
                                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                             have q25 := Cash.Proof.normMul _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q3 r.p) q24
                                             have q26 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨10000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) (⟨0, 90000000000, 0⟩) rfl
                                             have q27 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q25 q21) q26
                                             have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 90000000000, 0⟩) (⟨1, 0, 89999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                             have q31 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                             have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                             have q34 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                             have q37 := fun (q1 : ¬10 ^ 10 * r.p ≤ 10 ^ 11 * r.p) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q30 := (Cash.Proof.hmul _ _ _ _ _ q28
                                               (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 89999999999⟩) rfl) q29 :); have q32 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q30 q31 :);
                                               have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q32 q35 :); (Cash.Proof.hfalse q36 :)
                                             exact Classical.byContradiction q37))
    (fun _ => hv.mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q4
                           let q6 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                           have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                           have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q5 q7
                           have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hr
                           have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q10
                           have q12 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q14 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q15 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) q14
                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q17 := Cash.Proof.powSucc _ _ _ _ _ q15 (@Cash.Proof.normNat ℝ q3 10) q16
                           have q18 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                           have q20 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q17 q18) (@Cash.Proof.normNat ℝ q3 10) q19
                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                           have q22 := Cash.Proof.normMul _ _ _ _ _ q20 (@Cash.Proof.normAtom ℝ q3 r.p) q21
                           have q23 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
                           have q24 := @Cash.Proof.aLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 100000000000, 0⟩) (⟨0, 99999999999, 0⟩) rfl
                           have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (Cash.Proof.normNeg _ _ _ q22 q23) q24
                           have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 99999999999, 0⟩) (⟨1, 0, 99999999998⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                           have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                           have q31 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                           have q32 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                           have q35 := fun (q1 : ¬r.p ≤ 10 ^ 11 * r.p) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q28 := (Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q3
                             (⟨1, 0, 99999999998⟩) rfl) q27 :); have q30 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q28 q29 :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q30 q33 :);
                             (Cash.Proof.hfalse q34 :)
                           exact Classical.byContradiction q35))) 0 zero_le_one (le_refl 0)).bind (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                       let q4 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                                                                       let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                                       have q6 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                                                       have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) (@Cash.Proof.normOne ℝ q3) q6
                                                                                                       have q8 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                       have q9 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q5
                                                                                                       have q10 := Cash.Proof.normAdd _ _ _ _ _ q7 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q8 q9)
                                                                                                       have q11 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                                       have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q5
                                                                                                       have q13 := Cash.Proof.normAdd _ _ _ _ _ q10 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q11 q12)
                                                                                                       have q14 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 10)
                                                                                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q17 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q14 q15) q16
                                                                                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q19 := Cash.Proof.powSucc _ _ _ _ _ q17 (@Cash.Proof.normNat ℝ q3 10) q18
                                                                                                       have q20 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q22 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q19 q20) (@Cash.Proof.normNat ℝ q3 10) q21
                                                                                                       have q23 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                                                       have q24 := Cash.Proof.normMul _ _ _ _ _ q22 (@Cash.Proof.normAtom ℝ q3 r.p) q23
                                                                                                       have q25 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
                                                                                                       have q26 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 100000000000, 0⟩) (⟨0, 99999999999, 0⟩) rfl
                                                                                                       have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 99999999999, 0⟩ q4)
                                                                                                       have q28 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q24 q25) (Cash.Proof.left1 _ _ _ _ _ q26 q27)
                                                                                                       have q30 := @Cash.Proof.hpos ℝ q3 (⟨3199999999965, 0, 0⟩) rfl
                                                                                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999999965, 0, 0⟩) (⟨3199999999965, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q32 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q30 q31
                                                                                                       have q33 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                                                       have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 32) q33
                                                                                                       have q35 := @Cash.Proof.ajs ℝ q3 q5 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                                                                       have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 r.p) q34 q35
                                                                                                       have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 hr
                                                                                                       have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 32, 0⟩) (⟨99999999999, 0, 0⟩) (⟨0, 3199999999968, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999999999, 0, 0⟩) (⟨99999999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                                                                       have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                                                                                                       have q41 := Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q3 (⟨99999999999, 0, 0⟩) rfl) q40
                                                                                                       have q42 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨3199999999965, 0, 0⟩) (⟨0, 3199999999968, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                                       have q43 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨99999999999, 0, 0⟩ q4)
                                                                                                       have q44 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q32 q41 (Cash.Proof.right0 _ _ _ _ _ q42 q43)
                                                                                                       have q46 := fun (q1 : ¬r.p + 1 + 1 + 1 ≤ 10 ^ 11 * r.p) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28
                                                                                                         (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q45 :)
                                                                                                       exact Classical.byContradiction q46)) ?_
  rintro V ⟨c,total,hc,s⟩
  refine (Get.batch (fun i => second G (hc i)) _ (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : ℝ := Nat.cast (Fintype.card (RowIndex r))
                                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      let q4 := 10 ^ 18 * r.p - (r.p + 1 + 1 + 1)
                                                      let q5 := rexp q4
                                                      let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      let q8 := rexp (10 ^ 11 * r.p)
                                                      let q9 := Cash.Proof.pre (log q8) 1 Cash.Proof.eps
                                                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                      let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                      let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                      let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                                                      let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                      let q15 := Cash.Proof.node q10 q14
                                                      let q17 := log q5
                                                      have q18 := @And.left (0 < q5) (q17 = q4) (Cash.L.Rules.exp q4)
                                                      have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q18
                                                      let q20 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                      have q21 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q21
                                                      let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                      have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q22 (@Cash.Proof.aj ℝ q7 q12 q23)
                                                      have q26 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q17)
                                                      have q27 := @Cash.Proof.cLeaf ℝ q7 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q28 := @Cash.Proof.left1 ℝ _ q12 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q12 q27 (@Cash.Proof.azr ℝ q7 q12)
                                                      let q29 := Cash.Proof.pre q17 1 Cash.Proof.eps
                                                      have q30 := @Cash.Proof.cLeaf ℝ q7 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                      have q32 := Cash.Proof.left1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q7 q31)
                                                      let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                      let q34 := Cash.Proof.node q31 q33
                                                      have q37 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                      have q39 := @Cash.Proof.normNeg ℝ _ q2 q12 q38 (@Cash.Proof.normAtom ℝ q7 q2) q37
                                                      let q40 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                      let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                      have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) q39 (@Cash.Proof.aj ℝ q7 q41 q38)
                                                      have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (row_size r)
                                                      have q44 := @Cash.Proof.cLeaf ℝ q7 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q45 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                                      have q47 := @Cash.Proof.both ℝ _ q41 q38 q46 q12 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q48 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q8) (@Cash.Proof.normAtom ℝ _ _)
                                                      have q49 := @Cash.Proof.cLeaf ℝ q7 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q50 := @Cash.Proof.left0 ℝ _ q46 q12 q41 Cash.Proof.z q12 q49 (@Cash.Proof.azl ℝ q7 q12)
                                                      have q51 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                      have q53 := @Cash.Proof.left0 ℝ _ q52 q31 q10 Cash.Proof.z q31 q51 (@Cash.Proof.azl ℝ q7 q31)
                                                      have q54 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q55 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q56 := @Cash.Proof.both ℝ _ q10 q14 q52 q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q55 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q61 := @Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                      have q62 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                      have q63 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q64 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                      have q65 := Cash.L.log2Upper _ _ q62 (Cash.Proof.left1 _ _ _ _ _ q63 q64)
                                                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q67 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                      have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q67 rfl
                                                      have q69 := Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q70 := Cash.L.posScaleD _ _ _ 1 q61 q69 (Cash.L.packD _ _ q65)
                                                      have q71 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q70
                                                      have q72 := @Cash.Proof.hpos ℝ q7 (⟨2218070786192899197573984835, 0, 0⟩) rfl
                                                      have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2218070786192899197573984835, 0, 0⟩) (⟨2218070786192899197573984835, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2218070786192899197573984835, 0, 0⟩) (⟨0, 3199999679999999996500000000, 0⟩) q67 rfl
                                                      have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q76 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q7 10)
                                                      have q77 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q78 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q79 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q76 q77) q78
                                                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q81 := Cash.Proof.powSucc _ _ _ _ _ q79 (@Cash.Proof.normNat ℝ q7 10) q80
                                                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q83 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q84 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q81 q82) (@Cash.Proof.normNat ℝ q7 10) q83
                                                      let q85 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                                      have q86 := Cash.Proof.mLeaf _ _ _ (⟨100000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q85) rfl
                                                      have q87 := Cash.Proof.normMul _ _ _ _ _ q84 (@Cash.Proof.normAtom ℝ q7 r.p) q86
                                                      have q88 := Cash.Proof.normSub _ _ _ _ _ q87 (@Cash.Proof.normNeg ℝ _ _ q10 q52 (@Cash.Proof.normAtom ℝ _ _) q54) (@Cash.Proof.ajs ℝ _ _ q52)
                                                      have q89 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q88 (And.right (Cash.L.Rules.exp (10 ^ 11 * r.p)))
                                                      have q90 := @Cash.Proof.cLeaf ℝ q7 q85 (⟨100000000000, 0, 0⟩) (⟨0, 100000000000, 0⟩) rfl
                                                      have q91 := Cash.Proof.both _ _ _ _ _ _ _ q51 q90 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      let q92 := Cash.Proof.leaf ⟨0, 100000000000, 0⟩ q85
                                                      have q93 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q10 q92) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q91 (Cash.L.packD _ _ q89))
                                                      have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q9) (@Eq.refl Bool true)
                                                      have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000000, 0⟩) (⟨0, 1, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q85) rfl
                                                      have q96 := @Cash.Proof.aj ℝ q7 q52 (Cash.Proof.leaf ⟨100000000000, 0, 0⟩ q85)
                                                      have q97 := Cash.Proof.heqMul _ _ _ q93 (Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96)
                                                      have q98 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q71 q72 q75) q97 (@Cash.Proof.both ℝ _ _ _ q52 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q52)
                                                        (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                      have q103 := @Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                      have q104 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                      have q105 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                      have q106 := Cash.L.log2Lower _ _ q62 (Cash.Proof.left0 _ _ _ _ _ q104 q105)
                                                      have q107 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q108 := Cash.Proof.both _ _ _ _ _ _ _ q104 q107 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q109 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q67 rfl
                                                      have q111 := Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q112 := Cash.L.posScaleD _ _ _ 2 q103 q111 (Cash.L.negD _ _ 1 q108 (Cash.L.packD _ _ q106))
                                                      have q113 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q114 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                      have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q116 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q115 q112)
                                                      have q117 := @Cash.Proof.hpos ℝ q7 (⟨2218070754192902397573984870, 0, 0⟩) rfl
                                                      have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2218070754192902397573984870, 0, 0⟩) (⟨0, 2218070754192902397573984870, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q119 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2218070754192902397573984870, 0, 0⟩) (⟨3199999679999999996500000000, 0, 0⟩) q67 rfl
                                                      have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q121 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                      have q122 := @Cash.Proof.cLeaf ℝ q7 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q124 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                      have q125 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 32) q124
                                                      let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                                                      have q127 := @Cash.Proof.ajs ℝ q7 q126 (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                                      have q128 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r.p) q125 q127
                                                      have q129 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q128 hr
                                                      have q130 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q7 q85) rfl
                                                      have q132 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q133 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 31⟩) rfl) q132 (Cash.L.negD _ _ 5 q123 (Cash.L.packD _ _ q129))
                                                      have q134 := @Cash.Proof.cLeaf ℝ q7 q85 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
                                                      have q135 := Cash.Proof.both _ _ _ _ _ _ _ q113 q134 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q136 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q85)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q135 q133)
                                                      have q137 := @Cash.Proof.hpos ℝ q7 (⟨31999996799999999968, 0, 0⟩) rfl
                                                      have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31999996799999999968, 0, 0⟩) (⟨0, 31999996799999999968, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨31999996799999999968, 0, 0⟩) (⟨999999899999999999, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q85) rfl
                                                      have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q141 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 999999999999999999, 0⟩) (⟨1, 0, 2⟩) (⟨0, 333333333333333333, 0⟩) (@Cash.Proof.epsR ℝ q7 q85) rfl
                                                      have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q7 q29) rfl
                                                      have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
                                                      let q145 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 333333333333333333, 0⟩ q85) (Cash.Proof.leaf ⟨1, 0, 2⟩ q29)
                                                      have q146 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q145
                                                      have q147 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q148 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q149 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q79 q147) (@Cash.Proof.normNat ℝ q7 10) q148
                                                      have q150 := Cash.Proof.mLeaf _ _ _ (⟨1000000000, 0, 0⟩) (⟨1000000000, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q151 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q85) rfl
                                                      have q152 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q149 q150) (@Cash.Proof.normAtom ℝ q7 r.p) q151
                                                      have q153 := @Cash.Proof.ajs ℝ q7 q126 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                      have q154 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 r.p) (@Cash.Proof.normOne ℝ q7) q153
                                                      have q155 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have q156 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q126
                                                      have q157 := Cash.Proof.normAdd _ _ _ _ _ q154 (@Cash.Proof.normOne ℝ q7) (Cash.Proof.left0 _ _ _ _ _ q155 q156)
                                                      have q158 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                      have q159 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) q126
                                                      have q160 := Cash.Proof.normAdd _ _ _ _ _ q157 (@Cash.Proof.normOne ℝ q7) (Cash.Proof.left0 _ _ _ _ _ q158 q159)
                                                      have q161 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                      have q162 := Cash.Proof.both _ _ _ _ _ _ _ q161 q122 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q163 := @Cash.Proof.aLeaf ℝ q7 q85 (⟨1000000000000000000, 0, 0⟩) (⟨0, 1, 0⟩) (⟨999999999999999999, 0, 0⟩) rfl
                                                      let q164 := Cash.Proof.leaf ⟨999999999999999999, 0, 0⟩ q85
                                                      have q165 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) q164
                                                      have q166 := Cash.Proof.normSub _ _ _ _ _ q152 (Cash.Proof.normNeg _ _ _ q160 q162) (Cash.Proof.right1 _ _ _ _ _ q163 q165)
                                                      have q167 := @Cash.Proof.cLeaf ℝ q7 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q17) q167
                                                      have q169 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.node q164 q33)
                                                      have q170 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q164 q33) q169
                                                      have q171 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q166 q168 q170) (And.right (Cash.L.Rules.exp q4))
                                                      have q172 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                      have q173 := @Cash.Proof.cLeaf ℝ q7 q85 (⟨999999999999999999, 0, 0⟩) (⟨0, 999999999999999999, 0⟩) rfl
                                                      have q174 := Cash.Proof.both _ _ _ _ _ _ _ q173 q30 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q175 := Cash.Proof.both _ _ _ _ _ _ _ q172 q174 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q176 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q141 q144 q146) (Cash.L.negD _ _ 4 q175 (Cash.L.packD _ _ q171))
                                                      have q177 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q145) Cash.Proof.Kind.eq q176
                                                      have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                      have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 333333333333333333, 0⟩) (⟨3, 0, 0⟩) (⟨0, 999999999999999999, 0⟩) (@Cash.Proof.epsR ℝ q7 q85) rfl
                                                      have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q29) rfl
                                                      have q181 := Cash.Proof.mulL _ _ _ _ _ _ q179 q180 (@Cash.Proof.aj ℝ _ _ _)
                                                      let q182 := Cash.Proof.leaf ⟨0, 999999999999999999, 0⟩ q85
                                                      let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                      have q184 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q182 q183)
                                                      have q185 := Cash.Proof.heqMul _ _ _ q177 (Cash.Proof.mulL _ _ _ _ _ _ q178 q181 q184)
                                                      have q186 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 31999996799999999968, 0⟩) (⟨3, 0, 0⟩) (⟨0, 31999996799999999965, 0⟩) rfl
                                                      have q187 := @Cash.Proof.aLeaf ℝ q7 q85 (⟨999999899999999999, 0, 0⟩) (⟨0, 999999999999999999, 0⟩) (⟨0, 100000000000, 0⟩) rfl
                                                      let q188 := Cash.Proof.node q92 q183
                                                      have q189 := @Cash.Proof.right0 ℝ _ q182 q183 (Cash.Proof.leaf ⟨999999899999999999, 0, 0⟩ q85) q92 q188 q187 (@Cash.Proof.aj ℝ q7 q92 q183)
                                                      have q190 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 31999996799999999965, 0⟩ Cash.Proof.eps) q188
                                                      have q191 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q136 q137 q140) q185 (Cash.Proof.both _ _ _ _ _ _ _ q186 q189 q190)
                                                      have q192 := @Cash.Proof.aLeaf ℝ q7 Cash.Proof.eps (⟨0, 2218070754192902397573984870, 0⟩) (⟨0, 31999996799999999965, 0⟩) (⟨0, 2218070786192899197573984835, 0⟩) rfl
                                                      have q193 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3199999679999999996500000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q188
                                                      have q194 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2218070786192899197573984835, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨3199999679999999996500000000, 0, 0⟩
                                                        (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q188)
                                                      have q195 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q116 q117 q120) q191 (Cash.Proof.both _ _ _ _ _ _ _ q192 q193 q194)
                                                      have q196 := @Cash.Proof.right1 ℝ _ q92 q183 q33 Cash.Proof.z q92 q30 (@Cash.Proof.azr ℝ q7 q92)
                                                      have q197 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨3199999679999999996500000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q92
                                                      let q198 := Cash.Proof.node (Cash.Proof.leaf ⟨3199999679999999996500000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q92
                                                      have q199 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q196 q197) (@Cash.Proof.aj ℝ q7 q31 q198)
                                                      have q200 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 2218070786192899197573984835, 0⟩ Cash.Proof.eps) (Cash.Proof.node q31 q198)
                                                      have q202 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨2218070786192899197573984835, 0, 0⟩) (⟨0, 2218070786192899197573984835, 0⟩) rfl
                                                      have q203 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2218070786192899197573984835, 0, 0⟩ Cash.Proof.eps) q52 (Cash.Proof.leaf
                                                        ⟨0, 2218070786192899197573984835, 0⟩ Cash.Proof.eps) Cash.Proof.z q52 q202 (@Cash.Proof.azl ℝ q7 q52)
                                                      have q204 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3199999679999999996500000000, 0⟩)
                                                        (⟨3199999679999999996500000000, 0, 0⟩) rfl
                                                      have q205 := Cash.Proof.both _ _ _ _ _ _ _ q204 q90 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                      have q206 := Cash.Proof.right1 _ _ _ _ _ q205 (@Cash.Proof.azr ℝ q7 q31)
                                                      have q207 := Cash.Proof.both _ _ _ _ _ _ _ q203 q206 (@Cash.Proof.aj ℝ q7 q52 q31)
                                                      have q210 := fun (q1 : ¬q2 ≤ q5) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q16 : Cash.L.D q12 6) =>
                                                        Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q12) q26 q28 q32 _ 1 1 _ q16 (Cash.L.packD _ _ q19) (Cash.L.packD _ _ q25) (@Cash.L.topD ℝ q7 q34)
                                                        (@Eq.refl Bool true) :); have q59 := (fun (q6 : Cash.L.D q15 2) => have q57 := (@Cash.L.negD ℝ _ q15 (Cash.Proof.node q52 q31) 2 q56 q6 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                        (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q12) q48 q50 q53 _ _ 6 1 (Cash.L.refute _ _ q36) (@Cash.L.topD ℝ q7 q41) (Cash.L.negD _ _ 5 q47 (Cash.L.packD _ _ q43)) q57
                                                        (@Eq.refl Bool true) :) :); have q60 := (@Cash.L.unpackD ℝ q7 q15 Cash.Proof.Kind.ge (Cash.L.refute _ _ q59) :); have q101 := (fun (q99 : Cash.L.D q34 6) =>
                                                        Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q12) q26 q28 q32 _ 1 1 _ (@Cash.L.topD ℝ q7 q12) (Cash.L.packD _ _ q19)
                                                        (Cash.L.packD _ _ q25) q99 rfl :); have q102 := (@Cash.L.unpackD ℝ q7 q34 Cash.Proof.Kind.gt (Cash.L.refute _ _ q101) :);
                                                        have q201 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q102 q195 (Cash.Proof.right1 _ _ _ _ _ q199 q200) :);
                                                        have q208 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q98 q201 q207 :); have q209 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q208 q56 :);
                                                        (Cash.Proof.hfalse q209 :)
                                                      exact Classical.byContradiction q210))).map ?_

  intro W h sv su
  choose e t g using h
  exact ⟨fun i => e i.1 i.2, total.trans (Z := fun i j => (e i j).x) t,
    fun w hw i => g i.1 w hw v (s w (sv hw) (fun _ => p0 w (su hw)) i.1)
      (p1 w (su hw)) i.2⟩

/-! ## Reinforced tile cuts -/

def Stencil.cap {a} (c : r.Stencil a) (j) :=
  Cuts.box c.l (c.s j - 2*r.eta) (c.s j + 2*r.eta)

namespace Tile

/-- Cuts that enforce the slope bounds on both stencils. -/
def cut (e : r.Tile K Ω) (j) :=
  ((e.raw j).thenDo (e.t.left.cap j)).thenDo (e.t.right.cap j)

lemma length (e : r.Tile K Ω) (j) : (e.cut j).length = 6 := by
  simp [cut,Cuts.length,length_raw,Stencil.cap]

variable {e : r.Tile K Ω} {w : Watch K Ω}

lemma Sound.read {v} (h : e.Sound w v) (j) :
    w.Reads (e.cut j) v (e.x j) :=
  have a : r.eta < 2*r.eta := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  let q4 := Cash.Proof.pre (eta r) 1 Cash.Proof.eps
                                  have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q3 (eta r)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) q5
                                  have q7 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (eta r)) q6 q7
                                  have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (eta r)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (eta_pos r)
                                  have q11 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q13 := fun (q1 : ¬eta r < 2 * eta r) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q9 q10 q11) :)
                                  exact Classical.byContradiction q13)
  ((h.read_raw j).chain (v := e.t.left.cap j) ((h.left j).keep a)).chain
    (v := e.t.right.cap j) ((h.right j).keep a)

lemma fits {X Y : Trio (Ω → K)} (h : ∀ j, w.Reads (e.cut j) (X j) (Y j)) :
    e.t.Fits w Y := by
  have le (a : ℝ) : a - 2*r.eta ≤ a + 2*r.eta := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                     have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (eta_pos r)
                                                     let q5 := Cash.Proof.pre (eta r) 1 Cash.Proof.eps
                                                     have q6 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                       (@Cash.Proof.epsL ℝ _ _) rfl)) q6
                                                     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q7 (@Cash.Proof.ajs ℝ _ _ _)
                                                     have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (eta r)) q9
                                                     have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q5)
                                                     have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q10 q11
                                                     have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q14 := Cash.Proof.both _ _ _ _ _ _ _ q6 q13 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                     have q15 := @Cash.Proof.aLeaf ℝ q3 q5 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                                                     have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q13 (@Cash.Proof.azr ℝ _ _)
                                                     have q17 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q12 q14) q16
                                                     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                     have q21 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q23 := fun (q1 : ¬a - 2 * eta r ≤ a + 2 * eta r) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :);
                                                       have q20 := (Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q19 :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q20 q21 :);
                                                       (Cash.Proof.hfalse q22 :)
                                                     exact Classical.byContradiction q23)
  have f j (p : w.R.Point) := (e.raw j).rate (p.loc (w.e (X j)))
  have g j p := (e.t.left.cap j).rate (f j p)
  constructor
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact ((f j p).box_lo p.pos.le (le _) _).box (mark_safe e.t.compat) _ _
    · exact ((f j p).box_hi p.pos.le (le _) _).box (mark_safe e.t.compat.neg) _ _
  · intro j
    constructor <;> intro p <;> rw [h j p]
    · exact (g j p).box_lo p.pos.le (le _) _
    · exact (g j p).box_hi p.pos.le (le _) _

end Tile
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
