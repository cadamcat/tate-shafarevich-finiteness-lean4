-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Menu
public import OAI.NumberTheory.RankCircuits.PF.Reservoir

/-!
# Games from listings

We use dates t=N^8, lots scaled down by N^6, η=N^(-4).
A listing is just a finite family of menus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


def N (n : ℕ) : ℝ := n + 1
def date (n : ℕ) : ℕ := (n+1)^8
def η (n : ℕ) : ℝ := (N n ^ 4)⁻¹
def κ (n : ℕ) : ℝ := N n ^ 6

lemma Npos (n) : 0 < N n := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
                                have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q9
                                have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)))
                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                have q17 := fun (q1 : ¬0 < N n) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q15 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                                  (⟨1, 0, 0⟩) rfl) q13 (Cash.Proof.right0 _ _ _ _ _ q7 q14) :); have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q6 q15 q8 :); (Cash.Proof.hfalse q16 :)
                                exact Classical.byContradiction q17)
lemma date_pos (n) : 0 < date n := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Cash.Proof.Setup ℚ) := { f := Rat.instField, o := Rat.linearOrder, h := Rat.instIsStrictOrderedRing }
                                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℚ q2) (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       let q4 : ℚ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                       let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast n)) q3 (@Cash.Proof.azr ℚ q2 q5)
                                       have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℚ q2 n)
                                       have q8 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q5
                                       have q9 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℚ q2 (⟨1, 0, 0⟩) rfl) q7 q8
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q4) rfl
                                       have q11 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                       let q13 : ℚ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
                                       let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                       have q15 := Cash.Proof.mulR _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs ℚ q2 q5 q14)
                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps) rfl
                                       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q4) rfl
                                       have q18 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14
                                       have q19 := @Cash.Proof.aLeaf ℚ q2 q4 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℚ _ _ _)
                                       have q21 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q17 q8) q15 q20
                                       have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q9 q9 q21
                                       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q13) rfl
                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q13) rfl
                                       have q25 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 2 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                       let q27 : ℚ := Cash.Proof.pre (Nat.cast n) 4 Cash.Proof.eps
                                       let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                       have q29 := Cash.Proof.mulR _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℚ q2 q14 q28)
                                       have q30 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q28
                                       have q31 := @Cash.Proof.aLeaf ℚ q2 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj ℚ _ _ _)
                                       have q33 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q23 q18) q29 q32
                                       have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q4) rfl
                                       have q35 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 1 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q35 rfl
                                       let q37 := Cash.Proof.leaf ⟨2, 0, 0⟩ q4
                                       let q38 : ℚ := Cash.Proof.pre (Nat.cast n) 3 Cash.Proof.eps
                                       have q39 := @Cash.Proof.ajs ℚ q2 q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)
                                       let q40 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q28
                                       let q41 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) q37
                                       have q42 := @Cash.Proof.aj ℚ q2 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)) q41
                                       have q43 := Cash.Proof.mulR _ _ _ _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q39) q42
                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q4) rfl
                                       have q45 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
                                       have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q11 rfl
                                       let q48 := Cash.Proof.leaf ⟨4, 0, 0⟩ q13
                                       have q49 := @Cash.Proof.mulR ℚ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14) q37 q37 q41 q48 (Cash.Proof.node q48 q41) (Cash.Proof.mulR _ _ _ _ _ _ q44 q46 q39) q47
                                         (@Cash.Proof.ajs ℚ q2 q41 q48)
                                       have q50 := @Cash.Proof.aLeaf ℚ q2 q13 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                       let q51 := Cash.Proof.leaf ⟨6, 0, 0⟩ q13
                                       let q52 := Cash.Proof.node q40 q51
                                       have q53 := @Cash.Proof.left1 ℚ _ q40 (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) q48 q51 q52 q50 (@Cash.Proof.aj ℚ q2 q40 q51)
                                       have q54 := @Cash.Proof.aLeaf ℚ q2 q38 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q55 := @Cash.Proof.aLeaf ℚ q2 q4 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       let q56 := Cash.Proof.leaf ⟨4, 0, 0⟩ q38
                                       let q57 := Cash.Proof.leaf ⟨4, 0, 0⟩ q4
                                       have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℚ q2 q56 q57)
                                       have q59 := @Cash.Proof.aj ℚ q2 q52 (Cash.Proof.node q56 q57)
                                       have q60 := Cash.Proof.mulL _ _ _ _ _ _ q43 q49 (Cash.Proof.both _ _ _ _ _ _ _ q53 q58 q59)
                                       have q61 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q22 q22 q60
                                       have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q27) rfl
                                       have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q27) rfl
                                       have q64 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 4 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                       let q66 : ℚ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 8 Cash.Proof.eps)
                                       have q67 := Cash.Proof.mulR _ _ _ _ _ _ q63 q65 (@Cash.Proof.ajs ℚ q2 q28 q66)
                                       have q68 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q66
                                       have q69 := @Cash.Proof.aLeaf ℚ q2 q27 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℚ _ _ _)
                                       have q71 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q16 q62 q30) q67 q70
                                       have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q13) rfl
                                       have q73 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 2 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q73 rfl
                                       let q75 : ℚ := Cash.Proof.pre (Nat.cast n) 6 Cash.Proof.eps
                                       have q76 := @Cash.Proof.ajs ℚ q2 q51 (Cash.Proof.leaf ⟨6, 0, 0⟩ q75)
                                       let q77 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q66
                                       let q78 := Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ q75) q51
                                       have q79 := @Cash.Proof.aj ℚ q2 (Cash.Proof.node q77 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27)) q78
                                       have q80 := Cash.Proof.mulR _ _ _ _ _ _ q71 (Cash.Proof.mulL _ _ _ _ _ _ q72 q74 q76) q79
                                       have q81 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q13) rfl
                                       have q82 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 4 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q83 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q82 rfl
                                       have q84 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨36, 0, 0⟩) q25 rfl
                                       let q85 := Cash.Proof.leaf ⟨36, 0, 0⟩ q27
                                       have q86 := @Cash.Proof.mulR ℚ _ q40 q51 q51 q78 q85 (Cash.Proof.node q85 q78) (Cash.Proof.mulR _ _ _ _ _ _ q81 q83 q76) q84 (@Cash.Proof.ajs ℚ q2 q78 q85)
                                       have q87 := @Cash.Proof.aLeaf ℚ q2 q27 (⟨2, 0, 0⟩) (⟨36, 0, 0⟩) (⟨38, 0, 0⟩) rfl
                                       let q88 := Cash.Proof.leaf ⟨38, 0, 0⟩ q27
                                       let q89 := Cash.Proof.node q77 q88
                                       have q90 := @Cash.Proof.left1 ℚ _ q77 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) q85 q88 q89 q87 (@Cash.Proof.aj ℚ q2 q77 q88)
                                       have q91 := @Cash.Proof.aLeaf ℚ q2 q75 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                                       have q92 := @Cash.Proof.aLeaf ℚ q2 q13 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                                       have q93 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨12, 0, 0⟩ q75) (Cash.Proof.leaf ⟨12, 0, 0⟩ q13)
                                       have q94 := @Cash.Proof.aj ℚ q2 q89 (Cash.Proof.node (Cash.Proof.leaf ⟨12, 0, 0⟩ q75) (Cash.Proof.leaf ⟨12, 0, 0⟩ q13))
                                       have q95 := Cash.Proof.both _ _ _ _ _ _ _ q90 (Cash.Proof.both _ _ _ _ _ _ _ q91 q92 q93) q94
                                       have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q38) rfl
                                       have q97 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 3 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q97 rfl
                                       let q99 : ℚ := Cash.Proof.pre (Nat.cast n) 7 Cash.Proof.eps
                                       let q100 := Cash.Proof.leaf ⟨4, 0, 0⟩ q99
                                       have q101 := Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@Cash.Proof.ajs ℚ q2 q56 q100)
                                       have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℚ q2 q4) rfl
                                       have q103 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 1 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q103 rfl
                                       let q105 : ℚ := Cash.Proof.pre (Nat.cast n) 5 Cash.Proof.eps
                                       have q106 := @Cash.Proof.ajs ℚ q2 q57 (Cash.Proof.leaf ⟨4, 0, 0⟩ q105)
                                       let q107 := Cash.Proof.node q100 q56
                                       let q108 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q105) q57
                                       have q109 := Cash.Proof.mulR _ _ _ _ _ _ q101 (Cash.Proof.mulL _ _ _ _ _ _ q102 q104 q106) (@Cash.Proof.aj ℚ q2 q107 q108)
                                       have q110 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 3 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q111 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) q110 rfl
                                       have q112 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) q35 rfl
                                       let q113 := Cash.Proof.leaf ⟨24, 0, 0⟩ q105
                                       let q114 := Cash.Proof.leaf ⟨24, 0, 0⟩ q38
                                       have q115 := Cash.Proof.mulR _ _ _ _ _ _ q111 q112 (@Cash.Proof.ajs ℚ q2 q113 q114)
                                       have q116 := @Cash.Proof.aLeaf ℚ q2 q38 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                       have q117 := @Cash.Proof.aj ℚ q2 q100 (Cash.Proof.leaf ⟨28, 0, 0⟩ q38)
                                       have q118 := @Cash.Proof.aLeaf ℚ q2 q105 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                       have q119 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨28, 0, 0⟩ q105) q57
                                       have q120 := @Cash.Proof.aj ℚ q2 (Cash.Proof.node q100 (Cash.Proof.leaf ⟨28, 0, 0⟩ q38)) (Cash.Proof.node (Cash.Proof.leaf ⟨28, 0, 0⟩ q105) q57)
                                       have q121 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q116 q117) (Cash.Proof.left0 _ _ _ _ _ q118 q119) q120
                                       have q122 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q80 q86 q95) (Cash.Proof.mulL _ _ _ _ _ _ q109 q115 q121) (@Cash.Proof.aj ℚ _ _ _)
                                       have q123 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q38) rfl
                                       have q124 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 4 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q125 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q124 rfl
                                       have q126 := Cash.Proof.mulR _ _ _ _ _ _ q123 q125 (@Cash.Proof.ajs ℚ q2 q56 q100)
                                       have q127 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 2 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q128 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) q127 rfl
                                       have q129 := @Cash.Proof.mulR ℚ _ q40 q51 q56 q107 q113 (Cash.Proof.node q107 q113) q126 q128 (@Cash.Proof.aj ℚ q2 q107 q113)
                                       have q130 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℚ q2 q4) rfl
                                       have q131 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 4 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q132 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q131 rfl
                                       have q133 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) q45 rfl
                                       have q134 := @Cash.Proof.mulR ℚ _ q40 q51 q57 q108 q114 (Cash.Proof.node q114 q108) (Cash.Proof.mulR _ _ _ _ _ _ q130 q132 q106) q133 (@Cash.Proof.ajs ℚ q2 q108 q114)
                                       have q135 := Cash.Proof.mulL _ _ _ _ _ _ q129 q134 (@Cash.Proof.both ℚ _ q107 q113 q114 q108 _ _ _ (Cash.Proof.left1 _ _ _ _ _ q116 q117) (@Cash.Proof.right0 ℚ _ _ q57 q113 _ _
                                         (@Cash.Proof.aLeaf ℚ _ q105 _ _ _ rfl) q119) q120)
                                       have q136 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 3 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q137 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q136 rfl
                                       have q138 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 1 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q139 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q138 rfl
                                       have q140 := @Cash.Proof.ajs ℚ q2 (Cash.Proof.leaf ⟨16, 0, 0⟩ q75) (Cash.Proof.leaf ⟨16, 0, 0⟩ q27)
                                       have q141 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 3 (@Cash.Proof.epsL ℚ q2 Cash.Proof.eps)
                                       have q142 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q141 rfl
                                       have q143 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q11 rfl
                                       have q144 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨16, 0, 0⟩ q27) (Cash.Proof.leaf ⟨16, 0, 0⟩ q13)
                                       have q145 := @Cash.Proof.aLeaf ℚ q2 q27 (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                       have q146 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨16, 0, 0⟩ q75) (Cash.Proof.leaf ⟨16, 0, 0⟩ q13)
                                       have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.aj ℚ _ _ _)
                                       have q148 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q137 q139 q140) (Cash.Proof.mulR _ _ _ _ _ _ q142 q143 q144) q147
                                       have q149 := Cash.Proof.mulR _ _ _ _ _ _ q135 q148 (@Cash.Proof.ajs ℚ _ _ _)
                                       have q150 := @Cash.Proof.aLeaf ℚ q2 q27 (⟨38, 0, 0⟩) (⟨32, 0, 0⟩) (⟨70, 0, 0⟩) rfl
                                       let q151 := Cash.Proof.leaf ⟨70, 0, 0⟩ q27
                                       let q152 := Cash.Proof.node q77 q151
                                       have q153 := @Cash.Proof.left1 ℚ _ q77 q88 (Cash.Proof.leaf ⟨32, 0, 0⟩ q27) q151 q152 q150 (@Cash.Proof.aj ℚ q2 q77 q151)
                                       have q154 := @Cash.Proof.aLeaf ℚ q2 q75 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                       have q155 := @Cash.Proof.aLeaf ℚ q2 q13 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                       have q156 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨28, 0, 0⟩ q75) (Cash.Proof.leaf ⟨28, 0, 0⟩ q13)
                                       let q157 := Cash.Proof.node (Cash.Proof.leaf ⟨28, 0, 0⟩ q75) (Cash.Proof.leaf ⟨28, 0, 0⟩ q13)
                                       have q158 := Cash.Proof.both _ _ _ _ _ _ _ q153 (Cash.Proof.both _ _ _ _ _ _ _ q154 q155 q156) (@Cash.Proof.aj ℚ q2 q152 q157)
                                       have q159 := @Cash.Proof.aLeaf ℚ q2 q99 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                       have q160 := @Cash.Proof.aLeaf ℚ q2 q38 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
                                       have q161 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨8, 0, 0⟩ q99) (Cash.Proof.leaf ⟨56, 0, 0⟩ q38)
                                       have q162 := @Cash.Proof.aLeaf ℚ q2 q105 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
                                       have q163 := @Cash.Proof.aLeaf ℚ q2 q4 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                       have q164 := @Cash.Proof.aj ℚ q2 (Cash.Proof.leaf ⟨56, 0, 0⟩ q105) (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)
                                       let q165 := Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q99) (Cash.Proof.leaf ⟨56, 0, 0⟩ q38)
                                       let q166 := Cash.Proof.node (Cash.Proof.leaf ⟨56, 0, 0⟩ q105) (Cash.Proof.leaf ⟨8, 0, 0⟩ q4)
                                       have q167 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q159 q160 q161) (Cash.Proof.both _ _ _ _ _ _ _ q162 q163 q164) (@Cash.Proof.aj ℚ q2 q165 q166)
                                       have q168 := @Cash.Proof.aj ℚ q2 (Cash.Proof.node q152 q157) (Cash.Proof.node q165 q166)
                                       have q169 := Cash.Proof.mulL _ _ _ _ _ _ q122 q149 (Cash.Proof.both _ _ _ _ _ _ _ q158 q167 q168)
                                       have q170 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q61 q61 q169
                                       have q171 := Cash.Proof.normPowOne _ _ (@Eq.trans ℚ _ _ _ (@Cash.Rules.castNatAdd ℚ _ n _) (@Cash.Proof.normAdd ℚ _ _ _ q5 _ _ (@Cash.Proof.normAtom ℚ q2 (Nat.cast n)) (@Cash.Proof.normNat ℚ _ 1)
                                         (@Cash.Proof.ajs ℚ _ q5 _)))
                                       have q172 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q171 q21) q60
                                       have q173 := Eq.trans (@Cash.Rules.castNatPow ℚ q2 (n + 1) 8) (Cash.Proof.powDouble _ _ _ _ q172 q169)
                                       have q174 := @Cash.Proof.cLeaf ℚ q2 q75 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
                                       have q175 := @Cash.Proof.cLeaf ℚ q2 q13 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
                                       have q176 := Cash.Proof.both _ _ _ _ _ _ _ q174 q175 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q177 := @Cash.Proof.cLeaf ℚ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q178 := @Cash.Proof.cLeaf ℚ q2 (Cash.Proof.pre (Nat.cast n) 8 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q179 := Cash.Proof.both _ _ _ _ _ _ _ q177 q178 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q180 := @Cash.Proof.cLeaf ℚ q2 q27 (⟨70, 0, 0⟩) (⟨0, 70, 0⟩) rfl
                                       have q181 := Cash.Proof.both _ _ _ _ _ _ _ q179 q180 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q182 := Cash.Proof.both _ _ _ _ _ _ _ q181 q176 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q183 := @Cash.Proof.cLeaf ℚ q2 q99 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                       have q184 := @Cash.Proof.cLeaf ℚ q2 q38 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
                                       have q185 := Cash.Proof.both _ _ _ _ _ _ _ q183 q184 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q186 := @Cash.Proof.cLeaf ℚ q2 q105 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
                                       have q187 := @Cash.Proof.cLeaf ℚ q2 q4 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                       have q188 := Cash.Proof.both _ _ _ _ _ _ _ q186 q187 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q189 := Cash.Proof.both _ _ _ _ _ _ _ q185 q188 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q190 := Cash.Proof.both _ _ _ _ _ _ _ q182 q189 (@Cash.Proof.azl ℚ q2 Cash.Proof.z)
                                       have q191 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℚ q2) (Cash.Proof.normNeg _ _ _ q173 q190) (@Cash.Proof.azl ℚ _ _)
                                       have q194 := fun (q1 : ¬0 < date n) => have q192 := (@Cash.Proof.sendCmp ℚ q2 ℕ (Cash.embeddingNat ℚ) Cash.Proof.Kind.ge (date n) 0 (Cash.Proof.negLT _ _ _ q1) :);
                                         have q193 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q170 (Cash.Proof.certify _ _ _ _ q191 q192) q190 :); (Cash.Proof.hfalse q193 :)
                                       exact Classical.byContradiction q194)
lemma ηpos (n) : 0 < η n := by (set_option backward.isDefEq.respectTransparency false in
                                let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                let q4 := N n ^ 4
                                have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (N n))
                                have q6 := Cash.Proof.preB (N n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                have q8 := Cash.Proof.preB (N n) _ _ _ 2 2 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) q9
                                have q11 := Cash.Proof.invOther _ _ _ _ q10 q10 (@Cash.Proof.normAtom ℝ q3 (q4⁻¹))
                                have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q13 := Cash.Proof.normSub _ _ _ _ _ q11 q12 (@Cash.Proof.azr ℝ _ _)
                                have q15 := fun (q2 : 0 < q4⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 q2
                                have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (N n) 4 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q18 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 4 Cash.Proof.eps))
                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q17) q18
                                have q21 := fun (q16 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q16
                                have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q4))
                                let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps)
                                have q25 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (q4⁻¹)) q25
                                have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4⁻¹ 1 Cash.Proof.eps))
                                have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q26 q27
                                have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                have q34 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (N n)) q33 q34
                                have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Npos n)
                                have q37 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q36 q36 q7) (Cash.Proof.hmul _ _ _ _ _ q36 q36 q7) q9
                                have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (N n) 4 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q40 := fun (q1 : ¬0 < η n) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (Cash.Proof.negLT _ _ _ q1) :); have q31 := (fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.gt q24) =>
                                  Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q29 q25) :); have q32 := (Or.resolve_left (Or.imp q15 q21 (And.left q22)) q31 :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q37 q38 :);
                                  (Cash.Proof.hfalse q39 :)
                                exact Classical.byContradiction q40)
lemma κpos (n) : 0 < κ n := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have q3 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (N n))
                                have q4 := Cash.Proof.preB (N n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                have q6 := Cash.Proof.preB (N n) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                have q8 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q3 q5) (@Cash.Proof.normAtom ℝ q2 (N n)) q7
                                have q9 := Cash.Proof.preB (N n) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 6 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q12 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) q11
                                have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 6 Cash.Proof.eps))
                                have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q12 q13
                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q16 q17
                                have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Npos n)
                                have q20 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q19 q19 q5) q19 q7
                                have q21 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q20 q20 q10
                                have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 6 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q24 := fun (q1 : ¬0 < κ n) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (Cash.Proof.negLT _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q21 q22 :);
                                  (Cash.Proof.hfalse q23 :)
                                exact Classical.byContradiction q24)

lemma large_N : Tendsto N atTop atTop :=
  tendsto_atTop_mono (fun n => by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                   have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n))
                                     (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)))
                                     (Cash.Proof.right1 _ _ _ _ _ q3 q4)
                                   have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q9 := fun (q1 : ¬Nat.cast n ≤ N n) => have q6 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Cash.Proof.negLE _ _ _ q1) :); have q8 := (Cash.Proof.hadd _ _ _ _ _ q6 (@Cash.Proof.hpos ℝ q2
                                     (⟨1, 0, 0⟩) rfl) q7 :); (Cash.Proof.hfalse q8 :)
                                   exact Classical.byContradiction q9)) tendsto_natCast_atTop_atTop

lemma large_date : Tendsto date atTop atTop :=
  (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)

lemma date_eq (n) : (date n : ℝ) = N n ^ 8 := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := N n ^ 8
                                                  let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  let q5 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                  have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                  have q7 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                  let q9 : ℝ := Cash.Proof.pre (Nat.cast n) 2 Cash.Proof.eps
                                                  let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                  have q11 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q10
                                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                  have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                  have q14 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                  have q15 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
                                                  have q16 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q18 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q12 q13 q14) (Cash.Proof.mulR _ _ _ _ _ _ q6 q8 q11) q17
                                                  have q19 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _)
                                                    (@Cash.Proof.ajs ℝ _ _ _))) q18
                                                  have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) rfl
                                                  have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                                  have q22 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 2 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                  let q24 : ℝ := Cash.Proof.pre (Nat.cast n) 4 Cash.Proof.eps
                                                  let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                  have q26 := Cash.Proof.mulR _ _ _ _ _ _ q21 q23 (@Cash.Proof.ajs ℝ q4 q10 q25)
                                                  have q27 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25
                                                  have q28 := @Cash.Proof.aLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q30 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q12 q20 q15) q26 q29
                                                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                  have q32 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q32 rfl
                                                  let q34 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                                                  let q35 : ℝ := Cash.Proof.pre (Nat.cast n) 3 Cash.Proof.eps
                                                  have q36 := @Cash.Proof.ajs ℝ q4 q34 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35)
                                                  let q37 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q25
                                                  let q38 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q35) q34
                                                  have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9)) q38
                                                  have q40 := Cash.Proof.mulR _ _ _ _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q31 q33 q36) q39
                                                  have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                  have q42 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 2 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
                                                  have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q7 rfl
                                                  let q45 := Cash.Proof.leaf ⟨4, 0, 0⟩ q9
                                                  have q46 := @Cash.Proof.mulR ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10) q34 q34 q38 q45 (Cash.Proof.node q45 q38) (Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q36) q44
                                                    (@Cash.Proof.ajs ℝ q4 q38 q45)
                                                  have q47 := @Cash.Proof.aLeaf ℝ q4 q9 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                  let q48 := Cash.Proof.leaf ⟨6, 0, 0⟩ q9
                                                  let q49 := Cash.Proof.node q37 q48
                                                  have q50 := @Cash.Proof.left1 ℝ _ q37 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) q45 q48 q49 q47 (@Cash.Proof.aj ℝ q4 q37 q48)
                                                  have q51 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                  have q52 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                  let q53 := Cash.Proof.leaf ⟨4, 0, 0⟩ q35
                                                  let q54 := Cash.Proof.leaf ⟨4, 0, 0⟩ q5
                                                  have q55 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ q4 q53 q54)
                                                  have q56 := @Cash.Proof.aj ℝ q4 q49 (Cash.Proof.node q53 q54)
                                                  have q57 := Cash.Proof.mulL _ _ _ _ _ _ q40 q46 (Cash.Proof.both _ _ _ _ _ _ _ q50 q55 q56)
                                                  have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q24) rfl
                                                  have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q24) rfl
                                                  have q60 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 4 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                  let q62 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 8 Cash.Proof.eps)
                                                  have q63 := Cash.Proof.mulR _ _ _ _ _ _ q59 q61 (@Cash.Proof.ajs ℝ q4 q25 q62)
                                                  have q64 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62
                                                  have q65 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q67 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q12 q58 q27) q63 q66
                                                  have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) rfl
                                                  have q69 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 2 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q69 rfl
                                                  let q71 : ℝ := Cash.Proof.pre (Nat.cast n) 6 Cash.Proof.eps
                                                  have q72 := @Cash.Proof.ajs ℝ q4 q48 (Cash.Proof.leaf ⟨6, 0, 0⟩ q71)
                                                  let q73 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62
                                                  let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ q71) q48
                                                  have q75 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q73 (Cash.Proof.leaf ⟨2, 0, 0⟩ q24)) q74
                                                  have q76 := Cash.Proof.mulR _ _ _ _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q72) q75
                                                  have q77 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
                                                  have q78 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 4 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q79 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q78 rfl
                                                  have q80 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨36, 0, 0⟩) q22 rfl
                                                  let q81 := Cash.Proof.leaf ⟨36, 0, 0⟩ q24
                                                  have q82 := @Cash.Proof.mulR ℝ _ q37 q48 q48 q74 q81 (Cash.Proof.node q81 q74) (Cash.Proof.mulR _ _ _ _ _ _ q77 q79 q72) q80 (@Cash.Proof.ajs ℝ q4 q74 q81)
                                                  have q83 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨2, 0, 0⟩) (⟨36, 0, 0⟩) (⟨38, 0, 0⟩) rfl
                                                  let q84 := Cash.Proof.leaf ⟨38, 0, 0⟩ q24
                                                  let q85 := Cash.Proof.node q73 q84
                                                  have q86 := @Cash.Proof.left1 ℝ _ q73 (Cash.Proof.leaf ⟨2, 0, 0⟩ q24) q81 q84 q85 q83 (@Cash.Proof.aj ℝ q4 q73 q84)
                                                  have q87 := @Cash.Proof.aLeaf ℝ q4 q71 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                                                  have q88 := @Cash.Proof.aLeaf ℝ q4 q9 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                                                  have q89 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨12, 0, 0⟩ q71) (Cash.Proof.leaf ⟨12, 0, 0⟩ q9)
                                                  have q90 := @Cash.Proof.aj ℝ q4 q85 (Cash.Proof.node (Cash.Proof.leaf ⟨12, 0, 0⟩ q71) (Cash.Proof.leaf ⟨12, 0, 0⟩ q9))
                                                  have q91 := Cash.Proof.both _ _ _ _ _ _ _ q86 (Cash.Proof.both _ _ _ _ _ _ _ q87 q88 q89) q90
                                                  have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q35) rfl
                                                  have q93 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q93 rfl
                                                  let q95 : ℝ := Cash.Proof.pre (Nat.cast n) 7 Cash.Proof.eps
                                                  let q96 := Cash.Proof.leaf ⟨4, 0, 0⟩ q95
                                                  have q97 := Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@Cash.Proof.ajs ℝ q4 q53 q96)
                                                  have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                  have q99 := Cash.Proof.preB (Nat.cast n) _ _ _ 4 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q99 rfl
                                                  let q101 : ℝ := Cash.Proof.pre (Nat.cast n) 5 Cash.Proof.eps
                                                  have q102 := @Cash.Proof.ajs ℝ q4 q54 (Cash.Proof.leaf ⟨4, 0, 0⟩ q101)
                                                  let q103 := Cash.Proof.node q96 q53
                                                  let q104 := Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q101) q54
                                                  have q105 := Cash.Proof.mulR _ _ _ _ _ _ q97 (Cash.Proof.mulL _ _ _ _ _ _ q98 q100 q102) (@Cash.Proof.aj ℝ q4 q103 q104)
                                                  have q106 := Cash.Proof.preB (Nat.cast n) _ _ _ 2 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q107 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) q106 rfl
                                                  have q108 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) q32 rfl
                                                  let q109 := Cash.Proof.leaf ⟨24, 0, 0⟩ q101
                                                  let q110 := Cash.Proof.leaf ⟨24, 0, 0⟩ q35
                                                  have q111 := Cash.Proof.mulR _ _ _ _ _ _ q107 q108 (@Cash.Proof.ajs ℝ q4 q109 q110)
                                                  have q112 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                                  have q113 := @Cash.Proof.aj ℝ q4 q96 (Cash.Proof.leaf ⟨28, 0, 0⟩ q35)
                                                  have q114 := @Cash.Proof.aLeaf ℝ q4 q101 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                                  have q115 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨28, 0, 0⟩ q101) q54
                                                  have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q96 (Cash.Proof.leaf ⟨28, 0, 0⟩ q35)) (Cash.Proof.node (Cash.Proof.leaf ⟨28, 0, 0⟩ q101) q54)
                                                  have q117 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q112 q113) (Cash.Proof.left0 _ _ _ _ _ q114 q115) q116
                                                  have q118 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q76 q82 q91) (Cash.Proof.mulL _ _ _ _ _ _ q105 q111 q117) (@Cash.Proof.aj ℝ _ _ _)
                                                  have q119 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
                                                  have q120 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 4 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q121 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q120 rfl
                                                  have q122 := Cash.Proof.mulR _ _ _ _ _ _ q119 q121 (@Cash.Proof.ajs ℝ q4 q53 q96)
                                                  have q123 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 2 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q124 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) q123 rfl
                                                  have q125 := @Cash.Proof.mulR ℝ _ q37 q48 q53 q103 q109 (Cash.Proof.node q103 q109) q122 q124 (@Cash.Proof.aj ℝ q4 q103 q109)
                                                  have q126 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                  have q127 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 4 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q128 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q127 rfl
                                                  have q129 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) q42 rfl
                                                  have q130 := @Cash.Proof.mulR ℝ _ q37 q48 q54 q104 q110 (Cash.Proof.node q110 q104) (Cash.Proof.mulR _ _ _ _ _ _ q126 q128 q102) q129 (@Cash.Proof.ajs ℝ q4 q104 q110)
                                                  have q131 := Cash.Proof.mulL _ _ _ _ _ _ q125 q130 (@Cash.Proof.both ℝ _ q103 q109 q110 q104 _ _ _ (Cash.Proof.left1 _ _ _ _ _ q112 q113) (@Cash.Proof.right0 ℝ _ _ q54 q109 _ _
                                                    (@Cash.Proof.aLeaf ℝ _ q101 _ _ _ rfl) q115) q116)
                                                  have q132 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q133 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q132 rfl
                                                  have q134 := Cash.Proof.preB (Nat.cast n) _ _ _ 3 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q135 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q134 rfl
                                                  have q136 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ q71) (Cash.Proof.leaf ⟨16, 0, 0⟩ q24)
                                                  have q137 := Cash.Proof.preB (Nat.cast n) _ _ _ 1 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                  have q138 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q137 rfl
                                                  have q139 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q7 rfl
                                                  have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ q24) (Cash.Proof.leaf ⟨16, 0, 0⟩ q9)
                                                  have q141 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                                  have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ q71) (Cash.Proof.leaf ⟨16, 0, 0⟩ q9)
                                                  have q143 := Cash.Proof.both _ _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q144 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q133 q135 q136) (Cash.Proof.mulR _ _ _ _ _ _ q138 q139 q140) q143
                                                  have q145 := Cash.Proof.mulR _ _ _ _ _ _ q131 q144 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q146 := @Cash.Proof.aLeaf ℝ q4 q24 (⟨38, 0, 0⟩) (⟨32, 0, 0⟩) (⟨70, 0, 0⟩) rfl
                                                  let q147 := Cash.Proof.leaf ⟨70, 0, 0⟩ q24
                                                  let q148 := Cash.Proof.node q73 q147
                                                  have q149 := @Cash.Proof.left1 ℝ _ q73 q84 (Cash.Proof.leaf ⟨32, 0, 0⟩ q24) q147 q148 q146 (@Cash.Proof.aj ℝ q4 q73 q147)
                                                  have q150 := @Cash.Proof.aLeaf ℝ q4 q71 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                                  have q151 := @Cash.Proof.aLeaf ℝ q4 q9 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
                                                  have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨28, 0, 0⟩ q71) (Cash.Proof.leaf ⟨28, 0, 0⟩ q9)
                                                  let q153 := Cash.Proof.node (Cash.Proof.leaf ⟨28, 0, 0⟩ q71) (Cash.Proof.leaf ⟨28, 0, 0⟩ q9)
                                                  have q154 := Cash.Proof.both _ _ _ _ _ _ _ q149 (Cash.Proof.both _ _ _ _ _ _ _ q150 q151 q152) (@Cash.Proof.aj ℝ q4 q148 q153)
                                                  have q155 := @Cash.Proof.aLeaf ℝ q4 q95 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                                  have q156 := @Cash.Proof.aLeaf ℝ q4 q35 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
                                                  have q157 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨8, 0, 0⟩ q95) (Cash.Proof.leaf ⟨56, 0, 0⟩ q35)
                                                  have q158 := @Cash.Proof.aLeaf ℝ q4 q101 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
                                                  have q159 := @Cash.Proof.aLeaf ℝ q4 q5 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                                  have q160 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨56, 0, 0⟩ q101) (Cash.Proof.leaf ⟨8, 0, 0⟩ q5)
                                                  let q161 := Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q95) (Cash.Proof.leaf ⟨56, 0, 0⟩ q35)
                                                  let q162 := Cash.Proof.node (Cash.Proof.leaf ⟨56, 0, 0⟩ q101) (Cash.Proof.leaf ⟨8, 0, 0⟩ q5)
                                                  have q163 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q155 q156 q157) (Cash.Proof.both _ _ _ _ _ _ _ q158 q159 q160) (@Cash.Proof.aj ℝ q4 q161 q162)
                                                  have q164 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q148 q153) (Cash.Proof.node q161 q162)
                                                  have q165 := Cash.Proof.mulL _ _ _ _ _ _ q118 q145 (Cash.Proof.both _ _ _ _ _ _ _ q154 q163 q164)
                                                  have q166 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q19 q57) q165
                                                  have q167 := Cash.Proof.normPowOne _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ n _) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNat ℝ _ 1)
                                                    (@Cash.Proof.ajs ℝ _ _ _)))
                                                  have q168 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q167 q18) q57
                                                  have q169 := Eq.trans (@Cash.Rules.castNatPow ℝ q4 (n + 1) 8) (Cash.Proof.powDouble _ _ _ _ q168 q165)
                                                  have q170 := @Cash.Proof.cLeaf ℝ q4 q71 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
                                                  have q171 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
                                                  have q172 := Cash.Proof.both _ _ _ _ _ _ _ q170 q171 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q173 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q174 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast n) 8 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q175 := Cash.Proof.both _ _ _ _ _ _ _ q173 q174 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q176 := @Cash.Proof.cLeaf ℝ q4 q24 (⟨70, 0, 0⟩) (⟨0, 70, 0⟩) rfl
                                                  have q177 := Cash.Proof.both _ _ _ _ _ _ _ q175 q176 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q178 := Cash.Proof.both _ _ _ _ _ _ _ q177 q172 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q179 := @Cash.Proof.cLeaf ℝ q4 q95 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                  have q180 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
                                                  have q181 := Cash.Proof.both _ _ _ _ _ _ _ q179 q180 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q182 := @Cash.Proof.cLeaf ℝ q4 q101 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
                                                  have q183 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                  have q184 := Cash.Proof.both _ _ _ _ _ _ _ q182 q183 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q185 := Cash.Proof.both _ _ _ _ _ _ _ q181 q184 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q186 := Cash.Proof.both _ _ _ _ _ _ _ q178 q185 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q187 := Cash.Proof.normSub q2 _ _ _ _ q166 (Cash.Proof.normNeg _ _ _ q169 q186) q186
                                                  have q188 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (Nat.cast (date n)) q2) => Cash.Proof.certify _ _ _ _ q187 q3
                                                  have q191 := fun (q189 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (Nat.cast (date n))) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ q169
                                                    (@Cash.Proof.normNeg ℝ _ q2 _ _ q166 q186) q186) q189
                                                  have q193 := @Cash.Proof.mzl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                  have q194 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q4) q193
                                                  have q196 := fun (q192 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q195 := (Cash.Proof.hadd _ _ _ _ _ q192 q194 (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :);
                                                    (Cash.Proof.hfalse q195 :)
                                                  have q199 := fun (q1 : ¬Nat.cast (date n) = q2) => have q197 := (Or.resolve_left (Or.imp q188 q191 (Cash.Proof.neCases _ _ _ q1)) q196 :); have q198 := (Cash.Proof.hadd _ _ _ _ _ q197
                                                    (@Cash.Proof.hz ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q198 :)
                                                  exact Classical.byContradiction q199)

lemma log_date (n) : log (date n) ≤ 8 * N n := by
  rw [date_eq, Real.log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
   have q6 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (N n)) q5 q6
   have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (N n))) q8
   have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps))
   have q11 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
   have q12 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q7 q9 (Cash.Proof.left0 _ _ _ _ _ q10 q11)
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Real.log_le_sub_one_of_pos (Npos n))
   have q14 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (N n) 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 8) (@Cash.Proof.normAtom ℝ q3 (N n)) q15
   have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (N n) 1 Cash.Proof.eps) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q18 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 8) (@Cash.Proof.normAtom ℝ q3 (log (N n))) q19
   have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
   have q22 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q16 q17) q21
   have q24 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (N n)) 1 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (N n) 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) q26 rfl
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj ℝ _ _ _)
   have q32 := fun (q1 : ¬Nat.cast 8 * log (N n) ≤ 8 * N n) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (Cash.Proof.negLE _ _ _ q1) :); have q29 := (Cash.Proof.hmul _ _ _ _ _ q23 (@Cash.Proof.hpos ℝ q3
     (⟨1, 0, 7⟩) rfl) q28 :); have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q29 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q30 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q31 :)
   exact Classical.byContradiction q32)

lemma small_η : Tendsto η atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp large_N).inv_tendsto_atTop


def phase (C : Chart S) (c : ℝ) (n : ℕ) : Temp C.P :=
  ⟨min (max 0 (c / date n)) C.P.μ, le_min (le_max_left ..) C.P.μpos.le, min_le_right ..⟩

lemma phase_eventually (C : Chart S) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, (phase C c n).val = c / date n := by
  have t : Tendsto (fun n => c / (date n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)
  filter_upwards [t.eventually (ge_mem_nhds C.P.μpos)] with n hn
  dsimp [phase]
  rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : ℝ := Nat.cast (date n)
                        let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q4 q5
                        have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hc
                        have q10 := fun (q8 : 0 ≤ q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                          (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q8
                        have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q12
                        have q14 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                        have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q13 q14
                        have q17 := fun (q11 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 q11
                        have q18 := Or.imp q10 q17 (And.left (@Cash.Rules.inv_rule ℝ q3 q2))
                        have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                          (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (date n))
                        have q23 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q19 q21 q20)
                        have q24 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                        have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q24) rfl
                        have q26 := Cash.Proof.hmul _ _ _ _ _ q7 (Or.resolve_right q18 q23) q25
                        have q27 := Eq.trans (@Cash.Rules.div_rule ℝ q3 c q2) (@Cash.Proof.normMul ℝ _ c _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ _ _) q25)
                        have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.azl ℝ _ _)
                        have q32 := fun (q1 : ¬0 ≤ c / q2) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q26 q30 q28 :);
                          (Cash.Proof.hfalse q31 :)
                        exact Classical.byContradiction q32)),min_eq_left hn]

lemma phase_zero (C : Chart S) (n) : phase C 0 n = C.P.frozen :=
  Subtype.ext (by simp [phase,Market.frozen,C.P.μpos.le])

lemma phase_pos (C : Chart S) {c : ℝ} (hc : 0 < c) (n) : 0 < (phase C c n).val := by
  dsimp [phase]; exact lt_min ((show 0 < c / (date n:ℝ) from by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : ℝ := Nat.cast (date n)
                                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                 have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                                                 have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q4) rfl
                                                                 have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q5
                                                                 have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q8 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 c q2) q6) q7
                                                                 have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q8 (@Cash.Proof.azl ℝ _ _)
                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                 have q12 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q11 q12
                                                                 have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 hc
                                                                 have q17 := fun (q15 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q2⁻¹))
                                                                   (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q15
                                                                 have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q19
                                                                 have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                 have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                                                 have q24 := fun (q18 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q18
                                                                 have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
                                                                 have q27 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                 have q28 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q27
                                                                 have q29 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q30 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q28 q29
                                                                 have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q30 (@Cash.Proof.ajs ℝ _ _ _)
                                                                 have q32 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
                                                                 have q33 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q31 q32) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q29
                                                                   (@Cash.Proof.azl ℝ _ _))
                                                                 have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                 have q36 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) =>
                                                                   have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q33 q34 :); (Cash.Proof.hfalse q35 :)
                                                                 have q37 := Or.resolve_right (Or.imp q17 q24 (And.left q25)) q36
                                                                 have q39 := fun (q1 : ¬0 < c / q2) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :);
                                                                   have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.hmul _ _ _ _ _ q14 q37 q5) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q38 :)
                                                                 exact Classical.byContradiction q39)).trans_le
    (le_max_right ..)) C.P.μpos

structure Listing (S : Scene) (K : Type) [Field K] where
  I : Type
  [fintype : Fintype I]
  menu : I → Menu S K

attribute [instance] Listing.fintype

variable (C : Chart S) (n : ℕ)

def Card.stock (g : Card S K) : Bundle C.Site K :=
  (g.rate / κ n) • lot (dpack ((g.round (date n)).lay.map (C.name ∘ g.site))
    (g.round (date n)).nonzero (g.round (date n)).integral)


def Menu.game (m : Menu S K) : Game C.Site K (Option m.I) where
  lot a := a.elim 0 (fun i => (m.card i).stock C n)
  nn := by
    rintro (_|i)
    · exact le_rfl
    · exact smul_nonneg (div_nonneg (m.card i).pos.le (κpos n).le) (lot_nn _)
  score a := (a.elim m.floor (fun i => (m.card i).score (date n))) / κ n

namespace Listing
variable (l : Listing S K)

abbrev Acts := (i : l.I) → Option (l.menu i).I

instance : Fintype l.Acts := Fintype.ofFinite _

def game : Game C.Site K l.Acts where
  lot a := ∑ i, ((l.menu i).game C n).lot (a i)
  nn _ := Finset.sum_nonneg (fun i _ => ((l.menu i).game C n).nn _)
  score a := ∑ i, ((l.menu i).game C n).score (a i)

def empty : Listing S K := ⟨Empty, Empty.elim⟩

def pay (c : ℝ) : Listing S K := ⟨l.I,fun i => (l.menu i).pay c⟩

lemma pay_lot (c : ℝ) : ((l.pay c).game C n).lot = (l.game C n).lot := rfl

end Listing


abbrev LocalPrice (C : Chart S) (a : Air K) (c : ℝ) (n : ℕ) :=
  QPrice C.Site a.v a.na (c / date n)

abbrev Air.State (a : Air K) (S : Scene) (c : ℝ) := PF.State S a.v a.na c

abbrev Air.Rep (a : Air K) (S : Scene) (c : ℝ) := PF.Rep S a.v a.na c

variable (a : Air K) {c : ℝ}

def Air.mark (p : LocalPrice C a c n) : a.State S c :=
  ⟨date n,date_pos n,p.pull C.name⟩

lemma Menu.reward (m : Menu S K) (p : LocalPrice C a c n) (j) :
    κ n * (m.game C n).reward (a.ticket p) j = m.action a.σ (a.mark C n p) j := by
  cases j with
  | none =>
    simp only [Game.reward,game,Option.elim_none,map_zero,action]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := m.floor
     let q3 := κ n * (0 + q2 / κ n)
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q7
     have q9 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 q9
     have q12 := fun (q4 : κ n = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
     let q14 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
     have q15 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) (@Cash.Proof.normAtom ℝ q5 ((κ n)⁻¹)) q16
     have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (κ n) 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.aj ℝ _ _ _)
     have q21 := fun (q13 : κ n * (κ n)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q13
     have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (κ n)))
     have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q25 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q24 q25
     have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (κpos n)
     have q28 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q27 q28)
     have q31 := Or.resolve_left (Or.imp q12 q21 (And.right (And.right q22))) q30
     let q32 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q32) rfl
     have q34 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (κ n) _ _ _ 1 q34) (@Eq.refl Bool true)
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
     have q38 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
     have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 ((κ n)⁻¹)) q39
     have q41 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 (κ n)) q40
     have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q41 (@Cash.Proof.azl ℝ _ _)
     have q43 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q2 1 q14))
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
     have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q42 q44
     let q46 := Cash.Proof.pre (κ n) 1 (Cash.Proof.pre q2 1 q14)
     have q47 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q45 q47) (@Cash.Proof.aj ℝ _ _ _)
     have q49 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q48 q37
     have q51 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q51
     have q53 := Cash.Proof.normSub _ _ _ _ _ q45 q52 (@Cash.Proof.ajs ℝ _ _ _)
     have q54 := fun (q50 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q53 q50
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) (@Eq.refl Bool true)
     have q58 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
     have q59 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q31 q36) (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58)
     have q61 := fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46))) => have q60 := (Cash.Proof.hadd _ _ _ _ _ q55 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q51
       (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
     have q64 := fun (q1 : ¬q3 = q2) => have q62 := (Or.resolve_left (Or.imp q49 q54 (Cash.Proof.neCases _ _ _ q1)) q61 :); have q63 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q31 q36) q62 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q51
       (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q63 :)
     exact Classical.byContradiction q64)
  | some i =>
    simp only [Game.reward,game,Option.elim_some,action,Card.stock,map_smul,Air.ticket_pack,
      smul_eq_mul,Card.play,Round.cost,Air.mark]
    rw [QPrice.pull_real,← Layout.map_comp]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := m.card i
     let q3 := q2.rate
     let q4 := q2.round (date n)
     have q5 := @Round.finite q2.D K qi1 q4
     let q6 := Layout.map q4.lay (Chart.name C ∘ q2.site)
     let q7 := DFunLike.coe a.σ ∘ q4.tensor
     let q8 := QPrice.real p q6 q7
     let q9 := q2.score (date n)
     let q10 := κ n * (q3 / κ n * q8 + q9 / κ n)
     have q11 := @Round.finite q2.D K qi1 (q2.round (Air.mark C n a p).t)
     let q12 := q9 + q3 * QPrice.real p q6 q7
     let q14 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q15 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℝ q14 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 (κ n)) q16
     have q18 := @Cash.Proof.azl ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q14) q17 q18
     have q21 := fun (q13 : κ n = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q13
     let q23 := (κ n)⁻¹
     let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
     have q25 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q24)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
     have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (κ n)) (@Cash.Proof.normAtom ℝ q14 q23) q26
     have q28 := @Cash.Proof.cLeaf ℝ q14 (Cash.Proof.pre (κ n) 1 q24) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q14) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.aj ℝ _ _ _)
     have q31 := fun (q22 : κ n * q23 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q22
     have q32 := And.right (And.right (@Cash.Rules.inv_rule ℝ q14 (κ n)))
     have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q35 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (κ n)) q34 q35
     have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (κpos n)
     have q38 := @Cash.Proof.cLeaf ℝ q14 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q33 q37 q38)
     have q41 := Or.resolve_left (Or.imp q21 q31 (And.right (And.right q32))) q40
     let q42 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q43 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q42)
     have q44 := Cash.Proof.preL (κ n) _ _ _ 1 (Cash.Proof.preR q3 _ _ _ 1 q43)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
     let q46 := Cash.Proof.pre q9 1 Cash.Proof.eps
     have q47 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q46)
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (κ n) _ _ _ 1 q47) (@Eq.refl Bool true)
     have q49 := Cash.Proof.mulR _ _ _ _ _ _ q45 q48 (@Cash.Proof.aj ℝ _ _ _)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q46) rfl
     let q51 := Cash.Proof.pre q3 1 q42
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q51) (@Eq.refl Bool true)
     let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q52 q50 (@Cash.Proof.aj ℝ q14 q53 q54)
     let q56 := Cash.Proof.node q53 q54
     let q57 := Cash.Proof.pre q3 1 (Cash.Proof.pre q23 1 q42)
     let q58 := Cash.Proof.pre (κ n) 1 q57
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     let q60 := Cash.Proof.pre q23 1 q46
     let q61 := Cash.Proof.pre (κ n) 1 q60
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     let q63 := Cash.Proof.node q59 q62
     have q64 := Cash.Proof.mulL _ _ _ _ _ _ q55 q49 (@Cash.Proof.ajs ℝ q14 q56 q63)
     have q66 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q42)
     have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
     have q68 := @Cash.Proof.normMul ℝ _ q3 q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) q53 (@Cash.Proof.normAtom ℝ q14 q3) (@Cash.Proof.normAtom ℝ q14 q8) q67
     have q69 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q9) q68 (@Cash.Proof.ajs ℝ q14 q54 q53)
     have q70 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q24)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
     have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q3) (@Cash.Proof.normAtom ℝ q14 q23) q71
     have q73 := Eq.trans (@Cash.Rules.div_rule ℝ q14 q3 (κ n)) q72
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q3 q24 q42 _ 1 q43) rfl
     have q75 := Cash.Proof.normMul _ _ _ _ _ q73 (@Cash.Proof.normAtom ℝ q14 q8) q74
     have q76 := @Cash.Proof.preR ℝ _ q23 q46 Cash.Proof.eps q46 1 (@Cash.Proof.epsR ℝ q14 q46)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
     have q78 := @Cash.Proof.normMul ℝ _ q9 q23 q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (@Cash.Proof.normAtom ℝ q14 q9) (@Cash.Proof.normAtom ℝ q14 q23) q77
     have q79 := Eq.trans (@Cash.Rules.div_rule ℝ q14 q9 (κ n)) q78
     have q80 := Cash.Proof.normAdd _ _ _ _ _ q75 q79 (@Cash.Proof.aj ℝ _ _ _)
     have q81 := @Cash.Proof.preL ℝ _ (κ n) Cash.Proof.eps q57 q57 1 (@Cash.Proof.epsL ℝ q14 q57)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
     have q83 := @Cash.Proof.preL ℝ _ (κ n) Cash.Proof.eps q60 q60 1 (@Cash.Proof.epsL ℝ q14 q60)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 (@Eq.refl Bool true)
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     have q87 := Cash.Proof.mulR _ _ _ _ _ _ q82 q84 (@Cash.Proof.aj ℝ q14 q85 q86)
     have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (κ n)) q80 q87
     have q89 := @Cash.Proof.cLeaf ℝ q14 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q90 := @Cash.Proof.cLeaf ℝ q14 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := @Cash.Proof.both ℝ _ q85 q86 q59 q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q89 q90 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q92 := Cash.Proof.node q85 q86
     have q93 := Cash.Proof.normSub _ _ _ _ _ q69 (@Cash.Proof.normNeg ℝ _ q10 q92 q63 q88 q91) (@Cash.Proof.ajs ℝ q14 q56 q63)
     have q94 := fun (q65 : Cash.Proof.cmp Cash.Proof.Kind.gt q10 q12) => Cash.Proof.certify _ _ _ _ q93 q65
     have q96 := @Cash.Proof.cLeaf ℝ q14 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := @Cash.Proof.cLeaf ℝ q14 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
     let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     have q100 := @Cash.Proof.both ℝ _ q53 q54 q98 q99 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     let q101 := Cash.Proof.node q98 q99
     have q102 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q69 q100) (@Cash.Proof.aj ℝ q14 q92 q101)
     have q103 := fun (q95 : Cash.Proof.cmp Cash.Proof.Kind.gt q12 q10) => Cash.Proof.certify _ _ _ _ q102 q95
     let q105 := Cash.Proof.node q63 q56
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q58) (@Eq.refl Bool true)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q61) (@Eq.refl Bool true)
     have q108 := @Cash.Proof.mulL ℝ _ q59 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q85 q86 q92 q106 q107 (@Cash.Proof.aj ℝ q14 q85 q86)
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q51) (@Eq.refl Bool true)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q46) rfl
     have q111 := @Cash.Proof.mulL ℝ _ q53 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q98 q99 q101 q109 q110 (@Cash.Proof.aj ℝ q14 q98 q99)
     have q112 := @Cash.Proof.mulL ℝ _ q63 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q92 q101 (Cash.Proof.node q92 q101) q108 q111 (@Cash.Proof.aj ℝ q14 q92 q101)
     have q113 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q41 q64) q112
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q58) rfl
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q14 q61) rfl
     have q116 := @Cash.Proof.mulL ℝ _ q85 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59 q62 q63 q114 q115 (@Cash.Proof.aj ℝ q14 q59 q62)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q51) rfl
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q14 q46) rfl
     have q119 := @Cash.Proof.mulL ℝ _ q98 q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q53 q54 q56 q117 q118 (@Cash.Proof.aj ℝ q14 q53 q54)
     have q120 := @Cash.Proof.mulL ℝ _ q92 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q63 q56 q105 q116 q119 (@Cash.Proof.aj ℝ q14 q63 q56)
     have q121 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q92 q101) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q105 q113 q120
     have q122 := @Cash.Proof.cLeaf ℝ q14 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q123 := @Cash.Proof.cLeaf ℝ q14 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q124 := Cash.Proof.both _ _ _ _ _ _ _ q122 q123 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q100 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
     have q127 := fun (q104 : Cash.Proof.Holds Cash.Proof.Kind.gt q105) => have q126 := (Cash.Proof.hadd _ _ _ _ _ q104 (Cash.Proof.heqMul _ _ _ q121 q112) q125 :); (Cash.Proof.hfalse q126 :)
     have q130 := fun (q1 : ¬q10 = q12) => have q128 := (Or.resolve_left (Or.imp q94 q103 (Cash.Proof.neCases _ _ _ q1)) q127 :); have q129 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q41 q64) q128 q125 :);
       (Cash.Proof.hfalse q129 :)
     exact Classical.byContradiction q130)

lemma Listing.play (l : Listing S K) (p : LocalPrice C a c n) :
    κ n * (l.game C n).play (a.ticket p) = ∑ i, (l.menu i).play a.σ (a.mark C n p) := by
  have he (j) : κ n * (l.game C n).reward (a.ticket p) j =
      ∑ i, (l.menu i).action a.σ (a.mark C n p) (j i) := by
    simp_rw [← Menu.reward]
    simp only [Game.reward,game,map_sum,← Finset.mul_sum, Finset.sum_add_distrib]

  choose b hb using fun i => Finite.exists_max ((l.menu i).action a.σ (a.mark C n p))
  apply le_antisymm
  · rw [← le_div_iff₀' (κpos n)]
    refine ciSup_le (fun j => (le_div_iff₀' (κpos n)).mpr ?_)
    rw [he]
    exact Finset.sum_le_sum fun i _ => Menu.le_play ..
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((l.game C n).le_play _ b) (κpos n).le)
    rw [he]
    exact Finset.sum_le_sum fun i _ => ciSup_le (hb i)

/-- Auxiliary format majorization, with date already chosen. -/
lemma Card.format_date (g : Card S K) :
    ∃ B, ∀ᶠ n in atTop, fmt (g.round (date n)).X ≤ B * N n := by
  obtain ⟨d,hd⟩ := g.format
  refine ⟨|d| * 8, ?_⟩
  filter_upwards [large_date.eventually hd] with n hn
  have h := Real.log_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (date n))) q3
                                 have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps))
                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                 have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                 have q9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q8
                                 have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q9 q10
                                 have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (date n))) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q13 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
                                 have q15 := fun (q1 : @Not (@LE.le ℝ _ 1 (Nat.cast (date n)))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.Proof.hadd _ _ _ _ _ q7
                                   (Cash.Proof.certify _ _ _ _ q12 q13) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q14 :)
                                 exact Classical.byContradiction q15) : 1 ≤ (date n : ℝ))
  rw [fmt]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := log (Nat.cast (Nat.card (g.round (date n)).X))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 d))
   let q6 := Cash.Proof.pre d 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 d) q7
   have q9 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |d| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|d|)) q8 q9
   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q5
   let q12 := Cash.Proof.pre (N n) 1 Cash.Proof.eps
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q12) rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 8) (@Cash.Proof.normAtom ℝ q4 (N n)) q13
   let q15 := log (Nat.cast (date n))
   let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q15) q17
   have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨8, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q18 q19) (log_date n)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR ℝ q4 q16) rfl
   have q23 := Cash.Proof.mulL _ _ _ _ _ _ q21 q22 (@Cash.Proof.aj ℝ _ _ _)
   have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 7⟩) rfl) q23
   have q25 := Cash.Proof.preL (|d|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q12)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := Cash.Proof.preR (N n) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q27 rfl
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs ℝ _ _ _)
   have q30 := Cash.Proof.preL (|d|) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) q30 rfl
   have q32 := Cash.Proof.preR q15 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) q32 rfl
   let q34 := Cash.Proof.pre |d| 1 q16
   let q35 := Cash.Proof.leaf ⟨0, 1, 7⟩ q34
   let q36 := Cash.Proof.pre q15 1 q6
   let q37 := Cash.Proof.leaf ⟨1, 0, 7⟩ q36
   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs ℝ q4 q35 q37)
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q29 q38 (@Cash.Proof.ajs ℝ _ _ _)
   have q40 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q11 q24 q39
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q43 := @Cash.Proof.normMul ℝ _ d q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q42 (@Cash.Proof.normAtom ℝ q4 d) (@Cash.Proof.normAtom ℝ q4 q15) q41
   let q44 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q45
   have q47 := @Cash.Proof.ajs ℝ q4 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
   have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q46 q47) hn
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q44) (@Eq.refl Bool true)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q36) (@Eq.refl Bool true)
   let q51 := Cash.Proof.leaf ⟨0, 1, 3⟩ q44
   let q52 := Cash.Proof.leaf ⟨1, 0, 3⟩ q36
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ q4 q51 q52)
   have q54 := Cash.Proof.hmul _ _ _ _ _ q48 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) q53
   have q55 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 d))
   have q56 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |d| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|d|)) (Cash.Proof.normNeg _ _ _ q8 q56) q57
   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 (And.left q55)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q26 q60 (@Cash.Proof.ajs ℝ _ _ _)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) q32 rfl
   let q63 := Cash.Proof.leaf ⟨0, 1, 7⟩ q36
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q31 q62 (@Cash.Proof.ajs ℝ q4 q35 q63)
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 q6)
   let q66 := Cash.Proof.pre |d| 1 q12
   let q67 := Cash.Proof.node q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
   have q68 := @Cash.Proof.ajs ℝ q4 q67 (Cash.Proof.node q63 q35)
   have q69 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q59 q24 (Cash.Proof.mulR _ _ _ _ _ _ q61 q64 q68)
   have q70 := @Cash.Proof.aLeaf ℝ q4 q36 (⟨1, 0, 3⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   let q71 := Cash.Proof.node q37 q35
   have q72 := @Cash.Proof.right0 ℝ _ q63 q35 q52 q37 q71 q70 (@Cash.Proof.aj ℝ q4 q37 q35)
   have q73 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.aj ℝ q4 q51 q71)
   have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q51 q71) q67
   have q75 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q54 q69 (Cash.Proof.right0 _ _ _ _ _ q73 q74)
   have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q15 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q15) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) h
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q79 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q80 := Cash.Proof.hmul _ _ _ _ _ q11 q76 (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q36) rfl
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q34) (@Eq.refl Bool true)
   have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 3⟩ q36) (Cash.Proof.leaf ⟨1, 0, 3⟩ q34)
   have q84 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q80 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83)
   have q85 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre |d| 1 Cash.Proof.eps)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) q85 rfl
   have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|d|)) (@Cash.Proof.normNat ℝ q4 8) q86
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q25 rfl
   have q89 := Cash.Proof.normMul _ _ _ _ _ q87 (@Cash.Proof.normAtom ℝ q4 (N n)) q88
   have q90 := @Cash.Proof.cLeaf ℝ q4 q66 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q89 q90) (@Cash.Proof.aj ℝ _ _ _)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q44) rfl
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 3⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q66) rfl
   have q95 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 3⟩ q44) (Cash.Proof.leaf ⟨0, 2, 0⟩ q66)
   have q98 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   have q99 := @Cash.Proof.aLeaf ℝ q4 q36 (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (⟨0, 1, 7⟩) rfl
   have q100 := @Cash.Proof.aLeaf ℝ q4 q34 (⟨0, 1, 7⟩) (⟨1, 0, 3⟩) (⟨1, 0, 7⟩) rfl
   let q101 := Cash.Proof.leaf ⟨1, 0, 7⟩ q34
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.aj ℝ q4 q63 q101)
   let q103 := Cash.Proof.node q63 q101
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ q98 q102 (@Cash.Proof.azl ℝ q4 q103)
   have q105 := @Cash.Proof.aLeaf ℝ q4 q66 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q107 := Cash.Proof.left1 _ _ _ _ _ q105 (@Cash.Proof.aj ℝ q4 q65 q106)
   have q108 := @Cash.Proof.aj ℝ q4 q103 (Cash.Proof.node q65 q106)
   have q111 := fun (q1 : ¬q2 ≤ |d| * 8 * N n) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (Cash.Proof.negLE _ _ _ q1) :); have q96 := (Cash.Proof.hmul _ _ _ _ _ q92 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95) :); have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q84 q96 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q75 q97 (Cash.Proof.both _ _ _ _ _ _ _ q104 q107 q108) :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q40 q109
     (@Cash.Proof.both ℝ _ q71 _ q103 _ _ _ _ (@Cash.Proof.both ℝ _ q37 q35 q63 q101 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
     (@Cash.Proof.both ℝ _ _ _ q65 q106 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q66 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q110 :)
   exact Classical.byContradiction q111)

lemma Listing.small (l : Listing S K) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j,
      bulk ((l.game C n).lot j) ≤ B * (N n / κ n) := by
  have one (m : Menu S K) (i : Option m.I) :
      ∃ B, ∀ᶠ n in atTop, bulk ((m.game C n).lot i) ≤ B * (N n / κ n) := by
    cases i with
    | none => exact ⟨0, .of_forall fun _ => by simp [Menu.game]⟩
    | some i =>
      obtain ⟨d,h⟩ := (m.card i).format_date

      refine ⟨(m.card i).rate * d, ?_⟩
      filter_upwards [h] with n hn
      simp only [Menu.game,Option.elim_some,Card.stock,map_smul,smul_eq_mul,bulk_pack]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := (m.card i).rate
       let q3 := fmt ((m.card i).round (date n)).X
       let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (N n) 1 Cash.Proof.eps)
       have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q5) rfl
       have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 d) (@Cash.Proof.normAtom ℝ q4 (N n)) q6
       let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q9 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q9
       have q11 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre (N n) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
       have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q10 q11) hn
       have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
         (@Card.pos S K qi1 (m.card i))
       have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       let q16 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
       have q17 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
       have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((κ n)⁻¹)) q15 q17
       have q20 := fun (q14 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 q14
       let q22 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
       have q23 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (κ n)) q23
       have q25 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q24 q25
       have q28 := fun (q21 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 q21
       have q29 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (κ n)))
       have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q32 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
       have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (κ n)) q31 q32
       have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (κpos n)
       have q35 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q37 := fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q30 q34 q35)
       have q38 := Or.resolve_right (Or.imp q20 q28 (And.left q29)) q37
       have q39 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
       have q41 := Cash.Proof.preL (N n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
       have q42 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL d _ _ _ 1 q41)
       have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
       have q44 := @Cash.Proof.preR ℝ _ ((κ n)⁻¹) q8 Cash.Proof.eps q8 1 (@Cash.Proof.epsR ℝ q4 q8)
       have q45 := @Cash.Proof.preR ℝ _ q2 q8 q16 (Cash.Proof.pre (κ n)⁻¹ 1 q8) 1 q44
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 (@Eq.refl Bool true)
       have q47 := Cash.Proof.mulL _ _ _ _ _ _ q43 q46 (@Cash.Proof.aj ℝ _ _ _)
       have q48 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.hmul _ _ _ _ _ q13 q38 q40) q47
       have q49 := @Cash.Proof.preL ℝ _ ((κ n)⁻¹) Cash.Proof.eps q8 q8 1 (@Cash.Proof.epsL ℝ q4 q8)
       have q50 := @Cash.Proof.preL ℝ _ q2 q16 q8 (Cash.Proof.pre (κ n)⁻¹ 1 q8) 1 q49
       have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true)
       have q52 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q2 _) (@Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ q4 ((κ n)⁻¹)) q40))
         (@Cash.Proof.normAtom ℝ q4 q3) q51
       have q53 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre d 1 Cash.Proof.eps)
       have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q53) rfl
       have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 d) q54
       have q56 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (N n) 1 q16)
       have q57 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL d _ _ _ 1 q56)
       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
       have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (N n)) (@Cash.Proof.normAtom ℝ q4 ((κ n)⁻¹)) q59
       have q61 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (N n) (κ n)) q60
       have q62 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre d 1 (Cash.Proof.pre (N n) 1 q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q63 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q55 q61 q58) q62
       have q64 := Cash.Proof.normSub _ _ _ _ _ q52 q63 (@Cash.Proof.ajs ℝ _ _ _)
       have q67 := fun (q1 : ¬q2 / κ n * q3 ≤ q2 * d * (N n / κ n)) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q64 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q66 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q48 q65
         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q62 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q66 :)
       exact Classical.byContradiction q67)
  choose g hg using fun (j : l.Acts) i => one (l.menu i) (j i)
  obtain ⟨b,hb⟩ := (Set.finite_range fun j => ∑ i, g j i).bddAbove
  refine ⟨|b|, abs_nonneg _, eventually_all.mpr fun j => ?_⟩
  filter_upwards [eventually_all.mpr (hg j)] with n hn
  simp only [game,map_sum]
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self j)).trans (le_abs_self _)) (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                                             have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q3 q4
                                                             have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Npos n)
                                                             have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                             let q9 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
                                                             have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q8 q10
                                                             have q13 := fun (q7 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q7
                                                             let q15 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
                                                             have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q16
                                                             have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                             have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                                                             have q21 := fun (q14 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
                                                             have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (κ n)))
                                                             have q24 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                             have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q3 q24
                                                             have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (κpos n)
                                                             have q27 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q29 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q26 q27)
                                                             have q30 := Or.resolve_right (Or.imp q13 q21 (And.left q22)) q29
                                                             have q31 := Cash.Proof.preL (N n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q9)
                                                             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                             have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q34 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n))
                                                               (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q32)) q33
                                                             have q35 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 1 q9))
                                                             have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q34 q35
                                                             have q39 := fun (q1 : ¬0 ≤ N n / κ n) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :);
                                                               have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q30 q32) q37 q33 :); (Cash.Proof.hfalse q38 :)
                                                             exact Classical.byContradiction q39))

/-- Scores to pay to compensate height for a warm mode:
c times the bill at infinity, none at finite. -/
def compRate : Place K → ℝ → ℝ
  | .arch _ => id
  | .fin _ => fun _ => 0

lemma Listing.compensate (l : Listing S K) (w : Place K) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, ∀ j,
      (phase C c n).val * (warm w).height (phase C c n) ((l.game C n).lot j) +
        (l.game C n).score j ≤ ((l.pay (compRate w c)).game C n).score j := by
  have menu (m : Menu S K) (j : Option m.I) : ∀ᶠ n in atTop,
      (phase C c n).val * (warm w).height (phase C c n) ((m.game C n).lot j) +
      (m.game C n).score j ≤ ((m.pay (compRate w c)).game C n).score j := by

    cases j with
    | none => exact .of_forall fun _ => by simp [Menu.game,Menu.pay]
    | some i =>
      filter_upwards [large_date.eventually (m.card i).arch,phase_eventually C hc] with n hn hk
      let r := (m.card i).round (date n)
      simp only [Menu.game,Menu.pay,Card.pay,Option.elim_some,Card.stock,map_smul,
        smul_eq_mul,Air.height_pack,hk]
      let v w := ((warm w).session (phase C c n)).ht ((warm w).σ ∘ r.tensor)
      have est w b (h : ∀ x, (warm w).v ((warm w).σ (r.tensor x)) ≤ exp b) : v w ≤ b :=
        ((warm w).session _).ht_le ((warm w).nz r.nonzero) h
      cases w with
      | arch σ =>
        have high := est (.arch σ) _ (hn σ)
        dsimp only [compRate,id]
        rw [← mul_assoc]
        apply (add_le_add (mul_le_mul_of_nonneg_left high
          (by (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               let q2 : ℝ := Nat.cast (date n)
               let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
               have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
               have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q4 q5
               have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hc
               let q9 := q2⁻¹
               have q11 := fun (q8 : 0 < q9) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q8
               let q13 := Cash.Proof.pre q2 1 Cash.Proof.eps
               have q14 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q14
               have q16 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
               have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q15 q16
               have q19 := fun (q12 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q12
               have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
               have q22 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
               have q23 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q3) (@Cash.Proof.normOne ℝ q3) q22
               have q24 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q25 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q23 q24
               have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q25 (@Cash.Proof.ajs ℝ _ _ _)
               have q27 := @Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
               have q28 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q26 q27) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q24 (@Cash.Proof.azl ℝ _ _))
               have q29 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q31 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) => have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q28 q29 :); (Cash.Proof.hfalse q30 :)
               have q32 := Or.resolve_right (Or.imp q11 q19 (And.left q20)) q31
               have q33 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q9 1 Cash.Proof.eps)
               have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q33) rfl
               have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
               let q37 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
               have q38 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
               have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((κ n)⁻¹)) q36 q38
               have q41 := fun (q35 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 q35
               let q43 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
               have q44 := @Cash.Proof.cLeaf ℝ q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (κ n)) q44
               have q46 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
               have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q45 q46
               have q49 := fun (q42 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q42
               have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (κ n)))
               have q52 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
               have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (κ n)) q4 q52
               have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (κpos n)
               have q55 := @Cash.Proof.cLeaf ℝ q3 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
               have q57 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q54 q55)
               have q58 := Or.resolve_right (Or.imp q41 q49 (And.left q50)) q57
               have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q4 (@Cash.Proof.azr ℝ _ _)) (@Card.pos S K qi1 (m.card i))
               have q60 := Cash.Proof.preL ((m.card i).rate) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q37)
               have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
               let q62 := Cash.Proof.pre (m.card i).rate 1 q37
               have q63 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q62)
               have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q63) (@Eq.refl Bool true)
               have q65 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q32 q34) (Cash.Proof.hmul _ _ _ _ _ q59 q58 q61) q64
               have q66 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ c q2) (@Cash.Proof.normMul ℝ _ c q9 _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ _ q9) q34)) (@Eq.trans ℝ _ _ _
                 (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q3 ((κ n)⁻¹)) q61)) q64
               have q67 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 (Cash.Proof.pre q9 1 q62)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q66 q67) (@Cash.Proof.azl ℝ _ _)
               have q71 := fun (q1 : ¬0 ≤ c / q2 * ((m.card i).rate / κ n)) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                 have q70 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q65 q69 q67 :); (Cash.Proof.hfalse q70 :)
               exact Classical.byContradiction q71))) (le_rfl)).trans
        apply le_of_eq
        have h1 := (m.card i).pos
        have h2 := κpos n
        have h3 : 0 < (date n : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (date n))) q3
                                          have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps))
                                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                                          have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have q9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q8
                                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q9 q10
                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast (date n))) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                          have q13 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
                                          have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q13) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _))
                                          have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q17 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (date n)))) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                            have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q14 q15 :); (Cash.Proof.hfalse q16 :)
                                          exact Classical.byContradiction q17)
        field_simp
        ring
      | fin e =>
        have high := est (.fin e) 0 fun x => by
          rw [Real.exp_zero]
          exact finEmb_norm_le_one e.2 ⟨_,r.integral x⟩
        dsimp only [compRate]
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         let q2 : ℝ := Nat.cast (date n)
         let q3 := m.card i
         let q4 := q3.rate
         let q5 := Session.ht (Air.session (warm (Place.fin e)) (phase C c n)) (DFunLike.coe (warm (Place.fin e)).σ ∘ (q3.round (date n)).tensor)
         let q6 := q3.score (date n)
         let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         have q9 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 c) q8 q9
         have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hc
         have q14 := fun (q12 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
           (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q12
         let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
         have q17 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q17
         have q19 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q18 q19
         have q22 := fun (q15 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 q15
         have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q2))
         have q25 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
         have q26 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q7) (@Cash.Proof.normOne ℝ q7) q25
         have q27 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q28 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q26 q27
         have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q28 (@Cash.Proof.ajs ℝ _ _ _)
         have q30 := @Cash.Proof.sendGap ℝ q7 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
         have q31 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q29 q30) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q27 (@Cash.Proof.azl ℝ _ _))
         have q32 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q34 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) => have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q31 q32 :); (Cash.Proof.hfalse q33 :)
         have q35 := Or.resolve_right (Or.imp q14 q22 (And.left q23)) q34
         have q36 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q36) rfl
         have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
         let q40 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
         have q41 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
         have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 ((κ n)⁻¹)) q39 q41
         have q44 := fun (q38 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 q38
         let q46 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
         have q47 := @Cash.Proof.cLeaf ℝ q7 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (κ n)) q47
         have q49 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
         have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q48 q49
         have q52 := fun (q45 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 q45
         have q53 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 (κ n)))
         have q55 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
         have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (κ n)) q8 q55
         have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (κpos n)
         have q58 := @Cash.Proof.cLeaf ℝ q7 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q60 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q54 q57 q58)
         have q61 := Or.resolve_right (Or.imp q44 q52 (And.left q53)) q60
         have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) q8 (@Cash.Proof.azr ℝ _ _)) (@Card.pos S K qi1 q3)
         have q63 := @Cash.Proof.epsR ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps)
         have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ((κ n)⁻¹) _ _ _ 1 q63) rfl
         let q65 := Cash.Proof.pre q5 1 Cash.Proof.eps
         have q66 := @Cash.Proof.cLeaf ℝ q7 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q66
         have q68 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
         have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q67 q68
         have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 high
         have q71 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q65 q65 1 (@Cash.Proof.epsL ℝ q7 q65)
         have q72 := @Cash.Proof.preL ℝ _ ((κ n)⁻¹) (Cash.Proof.pre q4 1 Cash.Proof.eps) q65 (Cash.Proof.pre q4 1 q65) 1 q71
         have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 (@Eq.refl Bool true)
         have q74 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q62 q61 q64) q70 q73
         have q75 := Cash.Proof.preL (q2⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 1 q65))
         have q76 := Cash.Proof.preR ((κ n)⁻¹) _ _ _ 1 (Cash.Proof.preL c _ _ _ 1 q75)
         have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q76 rfl
         have q78 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q35 q37) q74 q77
         have q79 := Eq.trans (@Cash.Rules.div_rule ℝ q7 q4 (κ n)) (@Cash.Proof.normMul ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ q7 ((κ n)⁻¹)) q64)
         have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
         have q81 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q7 q5) q80
         have q82 := Eq.trans (@Cash.Rules.div_rule ℝ q7 c q2) (@Cash.Proof.normMul ℝ _ c _ _ _ _ (@Cash.Proof.normAtom ℝ q7 c) (@Cash.Proof.normAtom ℝ _ _) q37)
         have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
         have q84 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q40)
         have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
         have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) (@Cash.Proof.normAtom ℝ q7 ((κ n)⁻¹)) q85
         have q87 := Eq.trans (@Cash.Rules.div_rule ℝ q7 q6 (κ n)) q86
         have q88 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q82 q81 q83) q87 (@Cash.Proof.ajs ℝ _ _ _)
         have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.normAtom ℝ q7 q3.bill) (@Cash.Proof.mzl ℝ _ _)
         have q90 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))
         have q91 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q89 q90
         have q92 := Cash.Proof.normMul _ _ _ _ _ q91 (@Cash.Proof.normAtom ℝ q7 ((κ n)⁻¹)) q85
         have q93 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q6 1 q40) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q94 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q92) q93
         have q95 := Cash.Proof.normSub _ _ _ _ _ q88 q94 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q93 (@Cash.Proof.azl ℝ _ _))
         have q98 := fun (q1 : ¬c / q2 * (q4 / κ n * q5) + q6 / κ n ≤ (q6 + 0 * q3.bill) / κ n) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
           have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q78 q96 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q97 :)
         exact Classical.byContradiction q98)
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_all.mpr fun i => menu (l.menu i) (j i)] with n hn
  simp only [game,pay,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hn i

end OAI.NumberTheory.RankCircuits.PF
