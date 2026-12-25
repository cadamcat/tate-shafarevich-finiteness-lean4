-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Relocate

/-! Double ultralimit of witnesses on charts: fitting the geometry. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis Set
open scoped Classical

namespace Chart
variable (C : Chart S)

set_option maxHeartbeats 4000000 in
/-- Hidden name and visible counterpart are near in the cooled CAT geometry. -/
lemma near [Price.Geometry]
    {v : AbsoluteValue K ℝ} {W} (p : Price W v) (h : C.Sound p.d 0)
    (x : S.Site) (hx : C.Ready x) :
    p.d (C.name x) (.inl (C.visible x)) ^ 2 ≤ 20*C.ε*C.R := by
  rcases em (x ∈ range S.core) with ⟨y,rfl⟩|hoff
  swap
  · rw [C.name_off x hoff,p.d_self]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.ε 1 Cash.Proof.eps))
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C.ε) q4 q5
     have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (@pos S C)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
     have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q8
     have q10 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q10
     have q12 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C.R) q11 q12
     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (@big S C)
     have q15 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))
     have q16 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 (Cash.Proof.right0 _ _ _ _ _ q10 q15)
     have q17 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.ε _ _ _ 1 q17) rfl
     have q19 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18
     have q20 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero ℝ q3)
     have q21 := Cash.Proof.powDouble _ _ _ _ q20 (@Cash.Proof.mzl ℝ q3 Cash.Proof.z)
     have q22 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre C.ε 1 Cash.Proof.eps)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q22 rfl
     have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 20) (@Cash.Proof.normAtom ℝ q3 C.ε) q23
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preL C.ε _ _ _ 1 q17) rfl
     have q26 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom ℝ q3 C.R) q25
     let q27 := Cash.Proof.pre C.ε 1 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
     have q28 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have q29 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q26 q28) (@Cash.Proof.azl ℝ _ _)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 19⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q27) rfl
     have q33 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q35 := fun (q1 : ¬0 ^ 2 ≤ 20 * C.ε * C.R) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (Cash.Proof.hmul _ _ _ _ _ q30 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 19⟩) rfl) q31 :);
       have q34 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q19 q32 q33 :); (Cash.Proof.hfalse q34 :)
     exact Classical.byContradiction q35)
  let z : C.H := ⟨y,hx (mem_range_self _)⟩
  let b := C.visible (S.core z)
  rw [C.name_core z z.prop]
  let d := p.d C.l C.r
  have lo : C.A ≤ d := h.length.1
  have hi : d ≤ 3*C.R := h.length.2
  have left : p.d C.l (.inr z) ≤ y+C.R := by simpa using! h.left z
  have right : p.d (.inr z) C.r ≤ d - (y+C.R) := by simpa using! h.right z
  have line : OnLine p C.l C.r (.inr z) (y+C.R) := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        let q2 := Price.d p (l C) (Sum.inr z)
                        let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q5 := Cash.Proof.pre y 1 Cash.Proof.eps
                        let q6 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                        have q7 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                        have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 y) (@Cash.Proof.normAtom ℝ q4 C.R) q7
                        let q9 := Cash.Proof.pre q2 1 Cash.Proof.eps
                        have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q10
                        have q12 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                        have q14 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (y + C.R)) => @Cash.Proof.certify _ q4 _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q12) q3
                        have q16 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                        let q20 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q8 q18) (@Cash.Proof.ajs ℝ q4 q19 q20)
                        have q22 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt (y + C.R) q2) => Cash.Proof.certify _ _ _ _ q21 q15
                        have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q12) left
                        have q25 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q26 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q28 := Cash.Proof.both _ _ _ _ _ _ _ q27 q10 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q30 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q20 q19)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q24 q28)
                        have q32 := @Cash.Proof.normAtom ℝ q4 (Price.d p (l C) (r C))
                        have q33 := Cash.Proof.normSub _ _ _ _ _ q32 (Cash.Proof.normNeg _ _ _ q8 q18) (@Cash.Proof.ajs ℝ _ _ q20)
                        have q34 := @Cash.Proof.normAtom ℝ q4 (Price.d p (Sum.inr z) (r C))
                        let q35 := Cash.Proof.pre (Price.d p (Sum.inr z) (r C)) 1 Cash.Proof.eps
                        have q36 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q37 := Cash.Proof.pre (Price.d p (l C) (r C)) 1 Cash.Proof.eps
                        let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                        let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                        have q40 := @Cash.Proof.aj ℝ q4 q20 (Cash.Proof.node q38 q39)
                        have q41 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q38 q39) q40
                        have q42 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q34 q36) q41
                        have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 right
                        have q44 := @Price.d_triangle (Site C) K qi1 v W p (l C) (Sum.inr z) (r C)
                        have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q34 (@Cash.Proof.aj ℝ _ q19 _)
                        have q46 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                        let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                        have q49 := @Cash.Proof.aj ℝ q4 q19 (Cash.Proof.node q48 q47)
                        have q50 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q47 q48) q49
                        have q51 := Cash.Proof.normSub _ _ _ _ _ q45 (Cash.Proof.normNeg _ _ _ q32 q46) q50
                        have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 q44
                        have q53 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q54 := Cash.Proof.both _ _ _ _ _ _ _ q46 q53 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                        have q55 := @Cash.Proof.right1 ℝ _ q19 (Cash.Proof.node q48 q47) (Cash.Proof.node q38 q39) Cash.Proof.z q19 q54 (@Cash.Proof.azr ℝ q4 q19)
                        have q56 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q4 q20 q19)
                        have q58 := fun (q1 : ¬q2 = y + C.R) => have q31 := (Or.resolve_right (Or.imp q14 q22 (Cash.Proof.neCases _ _ _ q1)) q30 :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q31
                          (Cash.Proof.hadd _ _ _ _ _ q43 q52 q56) (@Cash.Proof.both ℝ _ _ _ q20 q19 _ _ _ q18 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q57 :)
                        exact Classical.byContradiction q58)
                     | (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 _
                        let q2 := Price.d p (Sum.inr z) (r C)
                        let q3 := Price.d p (l C) (r C)
                        let q4 := q3 - (y + C.R)
                        let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q7 := Cash.Proof.pre y 1 Cash.Proof.eps
                        have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q9 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                        have q10 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ y _ _ _ _ (@Cash.Proof.normAtom ℝ _ y) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q11
                        let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
                        let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                        have q15 := @Cash.Proof.ajs ℝ q6 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                        let q16 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14
                        let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                        have q18 := Cash.Proof.right0 _ _ _ _ _ q15 (@Cash.Proof.aj ℝ q6 q16 q17)
                        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q12 q18
                        let q20 := Cash.Proof.pre q2 1 Cash.Proof.eps
                        have q21 := @Cash.Proof.cLeaf ℝ q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q21
                        let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                        have q24 := @Cash.Proof.aj ℝ q6 q16 (Cash.Proof.node q23 q17)
                        have q25 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q17 q23) q24
                        have q27 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q22 q25) q5
                        have q29 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q30 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q31 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q33 := Cash.Proof.both _ _ _ _ _ _ _ q32 q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (Cash.Proof.normNeg _ _ _ q19 q33) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q35 := fun (q28 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ q34 q28
                        let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                        let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                        let q39 := Cash.Proof.node q37 q38
                        let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                        let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                        let q42 := Cash.Proof.node q40 q41
                        have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ q23 _ q19 q22 q25) right
                        have q44 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q45 := Cash.Proof.both _ _ _ _ _ _ _ q8 q44 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q46 := Cash.Proof.both _ _ _ _ _ _ _ q21 q10 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q47 := @Cash.Proof.both ℝ _ q39 q42 q16 (Cash.Proof.node q23 q17) Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                        have q49 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q39 q42)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q43 q47)
                        have q51 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 y) (@Cash.Proof.normAtom ℝ q6 C.R) (@Cash.Proof.aj ℝ q6 q37 q41)
                        have q52 := @Cash.Proof.normAtom ℝ q6 (Price.d p (l C) (Sum.inr z))
                        let q53 := Cash.Proof.pre (Price.d p (l C) (Sum.inr z)) 1 Cash.Proof.eps
                        have q54 := @Cash.Proof.cLeaf ℝ q6 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
                        have q56 := @Cash.Proof.aj ℝ q6 q37 (Cash.Proof.node q41 q55)
                        have q57 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q41 q55) q56
                        have q58 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q52 q54) q57
                        have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 left
                        have q60 := @Price.d_triangle (Site C) K qi1 v W p (l C) (Sum.inr z) (r C)
                        have q61 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ q38 _ (@Cash.Proof.normAdd ℝ _ _ q2 _ q40 _ q52 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.ajs ℝ _ _ q40))
                          (@Cash.Proof.normNeg ℝ _ q3 q14 q38 (@Cash.Proof.normAtom ℝ q6 q3) q31) (@Cash.Proof.ajs ℝ _ _ q38)) q60
                        have q62 := @Cash.Proof.cLeaf ℝ q6 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q63 := Cash.Proof.left1 _ _ _ _ _ q62 (@Cash.Proof.azr ℝ q6 q41)
                        have q64 := Cash.Proof.right1 _ _ _ _ _ q63 (@Cash.Proof.aj ℝ q6 q40 q41)
                        have q65 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q37 q38) q64 (@Cash.Proof.aj ℝ q6 q39 q42)
                        have q67 := fun (q1 : ¬q2 = q4) => have q50 := (Or.resolve_right (Or.imp q27 q35 (Cash.Proof.neCases _ _ _ q1)) q49 :); have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q50
                          (Cash.Proof.hadd _ _ _ _ _ q59 q61 q65) (@Cash.Proof.both ℝ _ q16 _ q39 q42 _ _ _ q32 (@Cash.Proof.both ℝ _ q23 q17 q40 q41 _ _ _ (@Cash.Proof.cLeaf ℝ _ q20 _ _ rfl) q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                          (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q66 :)
                        exact Classical.byContradiction q67))


  have low : -C.R < y := C.lo z
  have high : y < C.R - 1 := C.hi z
  have be : b.val = S.core y := C.visible_val _ (C.named z)
  have dl : C.d C.L b = dist (-C.R) y := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have du : C.d b C.U = dist y C.R := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have lbd : p.d C.l (.inl b) ≤ y+C.R + 2*C.ε := by
    have := h.visible C.L b; rw [dl,Real.dist_eq] at this
    unfold l
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Price.d p (Sum.inl (L C)) (Sum.inl b)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := -C.R - y
     let q7 := Cash.Proof.pre C.R 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C.R) q8
     let q10 := Cash.Proof.pre y 1 Cash.Proof.eps
     have q11 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q11
     let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q15 := Cash.Proof.normSub _ _ _ _ _ q9 q12 (@Cash.Proof.aj ℝ q5 q13 q14)
     let q16 := |q6|
     let q17 := Cash.Proof.pre q16 1 Cash.Proof.eps
     have q18 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q16) q18
     let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     let q21 := Cash.Proof.node q20 q14
     have q22 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q14 q20) (@Cash.Proof.aj ℝ q5 q13 q21)
     have q24 := fun (q4 : |q6| = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q19 q22) q4
     have q26 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q29 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q20
     let q30 := Cash.Proof.node q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
     have q31 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q30
     have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q15 q28) q19 (Cash.Proof.left1 _ _ _ _ _ q29 q31)
     have q34 := fun (q25 : |q6| = -q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q25
     have q35 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
     have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q38 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
     have q39 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q37 q39
     have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (@pos S C)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q38) rfl
     have q43 := Cash.Proof.hmul _ _ _ _ _ q41 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q42
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q38) rfl
     have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C.ε) q44
     have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ y _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 C.R) (@Cash.Proof.ajs ℝ _ _ _)) q45 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     have q47 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q47 q8 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q49 := Cash.Proof.both _ _ _ _ _ _ _ q48 q11 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q46 q49) (@Cash.Proof.right1 ℝ _ _ q14 _ _ _ (@Cash.Proof.ajs ℝ _ _ q14) (@Cash.Proof.aj ℝ _ _ _))
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q38) rfl
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
     let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     let q55 := Cash.Proof.leaf ⟨0, 1, 1⟩ q7
     have q56 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj ℝ q5 q54 q55)
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
     let q58 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q58) (@Eq.refl Bool true)
     let q60 := Cash.Proof.leaf ⟨0, 1, 1⟩ q10
     let q61 := Cash.Proof.leaf ⟨1, 0, 1⟩ q58
     have q62 := Cash.Proof.mulL _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj ℝ q5 q60 q61)
     let q63 := Cash.Proof.node q60 q61
     have q64 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q54 q55) q63
     have q66 := @Cash.Proof.aLeaf ℝ q5 q38 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 1⟩ q38) q55
     have q68 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q38) q55) q63
     have q69 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q66 q67) q68
     let q71 := q2 - q16
     let q72 := |q71|
     have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q19 (@Cash.Proof.ajs ℝ _ _ q20)
     have q74 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := @Cash.Proof.cLeaf ℝ q5 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q77 := @Cash.Proof.both ℝ _ q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q76 Cash.Proof.z Cash.Proof.z Cash.Proof.z q74 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q78 := Cash.Proof.pre q72 (nat_lit 1) Cash.Proof.eps
     let q79 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q78
     have q80 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.node q76 q79)
     have q81 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q79 q76) q80
     have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q72) (Cash.Proof.normNeg _ _ _ q73 q77) q81
     have q83 := @And.right (0 ≤ |q71|) (q71 ≤ |q71| ∧ -q71 ≤ |q71| ∧ (|q71| = q71 ∨ |q71| = -q71)) (@Cash.Rules.abs_rule ℝ q5 q71)
     have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 (And.left q83)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q58) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q78) (@Eq.refl Bool true)
     let q88 := Cash.Proof.leaf ⟨0, 1, 1⟩ q58
     let q89 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q78
     have q90 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ q5 q88 q89)
     have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q17) (Cash.Proof.node q88 q89)
     have q92 := Cash.Proof.hmul _ _ _ _ _ q84 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q85 q90 q91)
     have q93 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q94 := @Cash.Proof.normNeg ℝ _ q72 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (@Cash.Proof.normAtom ℝ q5 q72) q93
     have q95 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
     have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q94 q95
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 this
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q78) rfl
     have q99 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 1⟩ q38) (Cash.Proof.leaf ⟨0, 1, 1⟩ q78)
     have q100 := Cash.Proof.hmul _ _ _ _ _ q97 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q42 q98 q99)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
     have q102 := Cash.Proof.mulL _ _ _ _ _ _ q101 q57 (@Cash.Proof.aj ℝ _ _ q60)
     have q103 := @Cash.Proof.aj ℝ q5 q55 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q17) q60)
     have q106 := @Cash.Proof.cLeaf ℝ q5 q17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q107 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q108 := @Cash.Proof.left1 ℝ _ q88 q89 (Cash.Proof.leaf ⟨0, 1, 1⟩ q78) Cash.Proof.z q88 q107 (@Cash.Proof.azr ℝ q5 q88)
     have q109 := Cash.Proof.right1 _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q5 q60 q88)
     let q110 := Cash.Proof.node q60 q88
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q106 q109 (@Cash.Proof.azl ℝ q5 q110)
     have q112 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q38) q55) q110
     have q114 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q115 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl ℝ q5 q13)
     have q117 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q118 := @Cash.Proof.cLeaf ℝ q5 q58 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q119 := @Cash.Proof.both ℝ _ q60 q61 q60 q88 q14 Cash.Proof.z q14 q117 q118 (@Cash.Proof.azr ℝ q5 q14)
     have q120 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q38) q55) q63 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q38) q55) q110 q13 q14 (Cash.Proof.node q13 q14) q116 q119 (@Cash.Proof.aj ℝ q5 q13 q14)
     have q122 := Cash.Proof.both _ _ _ _ _ _ _ q8 q11 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q123 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ y _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normNeg ℝ _ _ q13 _ q9 q26) (@Cash.Proof.ajs ℝ _ _ _)) low
     have q127 := @Cash.Proof.aLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q128 := Cash.Proof.right0 _ _ _ _ _ q127 (@Cash.Proof.aj ℝ q5 q54 q13)
     have q129 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q54 q13) (Cash.Proof.node q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58))
     have q132 := Cash.Proof.left1 _ _ _ _ _ q26 (@Cash.Proof.azr ℝ q5 q54)
     have q133 := @Cash.Proof.right0 ℝ _ q76 q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) Cash.Proof.z q79 q75 (@Cash.Proof.azl ℝ q5 q79)
     have q134 := Cash.Proof.both _ _ _ _ _ _ _ q27 q133 (@Cash.Proof.azl ℝ q5 q79)
     have q135 := Cash.Proof.both _ _ _ _ _ _ _ q132 q134 (@Cash.Proof.aj ℝ q5 q54 q79)
     have q140 := fun (q1 : ¬q2 ≤ y + C.R + 2 * C.ε) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q50 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q65 := (Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q56 q62 q64) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q43 q65 q69 :); have q125 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q13 q21)) =>
       have q104 := (Cash.Proof.heqMul _ _ _ q36 (Cash.Proof.mulL _ _ _ _ _ _ q53 q102 q103) :); have q105 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q100 q104 (@Cash.Proof.both ℝ _ _ _ q55 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q55)
       (@Cash.Proof.right1 ℝ _ _ q60 _ _ _ (@Cash.Proof.ajs ℝ _ _ q60) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q113 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q92 q105
       (Cash.Proof.right1 _ _ _ _ _ q111 q112) :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q70 q113 q120 :); have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q123 q121 q122 :);
       (Cash.Proof.hfalse q124 :) :); have q130 := (Cash.Proof.hadd _ _ _ _ _ q41 q51 (Cash.Proof.right0 _ _ _ _ _ q128 q129) :); have q138 := (fun (q126 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q7) q30)) => have q131 := (Cash.Proof.hadd _ _ _ _ _ q84 q126 (@Cash.Proof.right1 ℝ _ _ q30 _ _ _ (@Cash.Proof.both ℝ _ _ _ q20 _ _ _ _ q18 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q130 q131 q135 :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q97 q136 (@Cash.Proof.both ℝ _ _ _ q54 q79 _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q78 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q137 :) :); (Or.elim (Or.imp q24 q34 (And.right q35)) q125 q138 :)
     exact Classical.byContradiction q140)
  have rbd : p.d (.inl b) C.r ≤ d - (y+C.R) + 2*C.ε := by
    have := h.visible b C.U; rw [du,Real.dist_eq] at this
    change |p.d (.inl b) C.r - _| ≤ _ at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Price.d p (Sum.inl b) (r C)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := y - C.R
     let q7 := Cash.Proof.pre C.R 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C.R) q8
     let q10 := Cash.Proof.pre y 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q9 (@Cash.Proof.ajs ℝ q5 q11 q12)
     let q14 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
     have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (|q6|)) q15
     let q17 := Cash.Proof.node q12 q11
     let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q19 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.aj ℝ q5 q17 q18)
     have q21 := fun (q4 : |q6| = q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q4
     have q23 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q24 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     let q28 := Cash.Proof.node q26 q27
     have q29 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q25) q16 (@Cash.Proof.aj ℝ q5 q28 q18)
     have q31 := fun (q22 : |q6| = -q6) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q22
     have q32 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q6))
     let q34 := q2 - |q6|
     let q35 := |q34|
     let q36 := Cash.Proof.pre q35 (nat_lit 1) Cash.Proof.eps
     have q37 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q35) q37
     let q39 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
     have q40 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q38 q40
     have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 this
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q44 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q43
     have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 y) q24
     have q46 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q46
     have q48 := @Cash.Proof.ajs ℝ q5 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.R) q47 q48
     have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q26) q27
     have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q49 q45 q50) high
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
     let q55 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
     have q56 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q55
     have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q55) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
     have q58 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q56) q52 q57
     have q59 := Cash.Proof.hmul _ _ _ _ _ q51 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q58
     have q60 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q26
     let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q26
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q61 q62) q60 (@Cash.Proof.aj ℝ q5 q63 q27)
     have q65 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q63 q27) q18
     have q67 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q68 := Cash.Proof.right0 _ _ _ _ _ q67 (@Cash.Proof.azl ℝ q5 q26)
     have q69 := Cash.Proof.right0 _ _ _ _ _ q68 (@Cash.Proof.aj ℝ q5 q26 q27)
     have q70 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q63 q27) q18 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q28 (Cash.Proof.node q28 q18) q69 (@Cash.Proof.aj ℝ q5 q28 q18)
     have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q16 (@Cash.Proof.ajs ℝ _ _ q18)
     have q73 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q74 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q75 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q76 := Cash.Proof.both _ _ _ _ _ _ _ q73 q75 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q77 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
     let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q79 := @Cash.Proof.aj ℝ q5 q77 (Cash.Proof.node q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74))
     have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q35) (Cash.Proof.normNeg _ _ _ q72 q76) q79
     have q81 := @And.right (0 ≤ |q34|) (q34 ≤ |q34| ∧ -q34 ≤ |q34| ∧ (|q34| = q34 ∨ |q34| = -q34)) (@Cash.Rules.abs_rule ℝ q5 q34)
     have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (And.left q81)
     have q83 := @Cash.Proof.normAtom ℝ q5 (Price.d p (l C) (r C))
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
     have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C.R) q84
     have q86 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q86
     let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q89 := Cash.Proof.normSub _ _ _ _ _ q85 q87 (@Cash.Proof.aj ℝ q5 q55 q88)
     have q90 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q91 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q93 := Cash.Proof.normSub _ _ _ _ _ q83 (Cash.Proof.normNeg _ _ _ q89 q92) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 lo
     have q95 := Cash.Proof.normSub _ _ _ _ _ q83 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ y _ q11 q26 _ (@Cash.Proof.normAtom ℝ q5 y) (@Cash.Proof.normAtom ℝ q5 C.R) (@Cash.Proof.ajs ℝ _ q11 q26))
       (@Cash.Proof.both ℝ _ q26 q11 q12 q27 _ _ _ q8 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) (@Cash.Proof.ajs ℝ _ _ _)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q39) rfl
     have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C.ε) q96
     have q98 := Cash.Proof.normAdd _ _ _ _ _ q95 q97 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q99 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q100 := Cash.Proof.both _ _ _ _ _ _ _ q23 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q101 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Price.d p (l C) (r C)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := @Cash.Proof.cLeaf ℝ q5 q39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q101 q102 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q104 := Cash.Proof.both _ _ _ _ _ _ _ q100 q103 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (Cash.Proof.normNeg _ _ _ q98 q104) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q107 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := Cash.Proof.right0 _ _ _ _ _ q107 (@Cash.Proof.aj ℝ q5 q12 q11)
     have q109 := @Cash.Proof.aLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
     have q111 := Cash.Proof.right0 _ _ _ _ _ q109 (@Cash.Proof.aj ℝ q5 q88 q110)
     let q112 := Cash.Proof.node q88 q110
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ q101 q111 (@Cash.Proof.azl ℝ q5 q112)
     have q114 := Cash.Proof.both _ _ _ _ _ _ _ q108 q113 (@Cash.Proof.aj ℝ q5 q17 q112)
     let q115 := Cash.Proof.node q77 q11
     have q116 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q77 q11) (@Cash.Proof.aj ℝ q5 q12 q115)
     have q117 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q118 := Cash.Proof.right1 _ _ _ _ _ q117 (@Cash.Proof.azr ℝ q5 q88)
     have q119 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q5 q78 q88)
     have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q12 q115) (Cash.Proof.node q78 q88)
     have q122 := @Cash.Proof.right1 ℝ _ q77 q11 q27 Cash.Proof.z q77 q99 (@Cash.Proof.azr ℝ q5 q77)
     have q123 := @Cash.Proof.both ℝ _ q26 q27 q12 q115 Cash.Proof.z q77 q77 q8 q122 (@Cash.Proof.azl ℝ q5 q77)
     have q124 := Cash.Proof.right0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q5 q88)
     have q125 := @Cash.Proof.both ℝ _ q28 q18 (Cash.Proof.node q12 q115) (Cash.Proof.node q78 q88) q77 q88 (Cash.Proof.node q77 q88) q123 q124 (@Cash.Proof.aj ℝ q5 q77 q88)
     have q133 := fun (q1 : ¬q2 ≤ d - (y + C.R) + 2 * C.ε) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82
       (Cash.Proof.hadd _ _ _ _ _ q94 q106 q114) (Cash.Proof.both _ _ _ _ _ _ _ q116 q119 q120) :); have q128 := (fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17 q18)) =>
       have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q59 (Cash.Proof.left0 _ _ _ _ _ q64 q65) :); have q71 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q44 q66 q70 :);
       have q126 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q71 q121 q125 :); have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q126 (@Cash.Proof.both ℝ _ _ _ q77 q88 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q86 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q127 :) :); have q131 := (fun (q129 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q28 q18)) => Cash.Proof.hfalse
       (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q42 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ q129 q121 q125) (@Cash.Proof.both ℝ _ _ _ q77 q88 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q86 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))) :);
       (Or.elim (Or.imp q21 q31 (And.right q32)) q128 q131 :)
     exact Classical.byContradiction q133)
  apply (line_stable p (C.Apos.trans_le lo) line (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                      let q5 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
                                                      have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                      have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 C.ε) q4 q6
                                                      have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (@pos S C)
                                                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q5) rfl
                                                      have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 C.ε) q9
                                                      have q11 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have q12 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q5)
                                                      have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                                                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                                      have q17 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q19 := fun (q1 : ¬0 ≤ 2 * C.ε) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hmul _ _ _ _ _ q14
                                                        (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q15 :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q16 q17 :); (Cash.Proof.hfalse q18 :)
                                                      exact Classical.byContradiction q19)) lbd rbd).trans
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Price.d p (l C) (r C)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q7 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
   have q8 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q6 q8
   have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (@pos S C)
   let q11 := Cash.Proof.pre C.R 1 Cash.Proof.eps
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q11) rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 C.R) q12
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q15
   have q17 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨3, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q17) hi
   have q19 := Cash.Proof.preL C.ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q11)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.preL C.ε _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   let q23 := Cash.Proof.pre C.ε 1 q14
   let q24 := Cash.Proof.pre C.ε 1 q11
   have q25 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨3, 0, 0⟩ q24)
   have q26 := Cash.Proof.hmul _ _ _ _ _ q10 q18 (Cash.Proof.mulR _ _ _ _ _ _ q22 q20 q25)
   have q27 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 C.ε) q27
   have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q28 q29
   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@small S C)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q34 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
   have q35 := Cash.Proof.hmul _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q34)
   have q36 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q36
   have q38 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 C.R) q37 q38
   have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (@big S C)
   have q41 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q35 q40 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q36 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q42 := Cash.Proof.preR C.ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q11)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   have q44 := Cash.Proof.preB C.ε _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q44 rfl
   have q46 := Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@Cash.Proof.ajs ℝ _ _ _)
   have q47 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q41 q10 q46
   let q48 := Cash.Proof.pre C.ε 2 Cash.Proof.eps
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj ℝ _ _ _)
   have q52 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q47 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q51
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 C.ε) q53
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q14) rfl
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q3) q55
   have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
   have q58 := Cash.Proof.preR C.ε _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q58 rfl
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q44 rfl
   have q61 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ q23) (Cash.Proof.leaf ⟨4, 0, 0⟩ q48)
   have q62 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q56 q54 q57) q54 (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61)
   have q63 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 20) (@Cash.Proof.normAtom ℝ q5 C.ε) q64
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q19 rfl
   have q67 := Cash.Proof.normMul _ _ _ _ _ q65 (@Cash.Proof.normAtom ℝ q5 C.R) q66
   have q68 := Cash.Proof.normSub _ _ _ _ _ q62 (Cash.Proof.normNeg _ _ _ q67 q63) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q48) rfl
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 3⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) (@Eq.refl Bool true)
   let q73 := Cash.Proof.leaf ⟨0, 5, 0⟩ q24
   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q71 q72 (@Cash.Proof.aj ℝ q5 q73 q74)
   have q76 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.node q73 q74)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q80 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q79
   have q81 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q82 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q41 q80 (Cash.Proof.left1 _ _ _ _ _ q81 q82)
   have q84 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q10 q83 q78
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q24) rfl
   have q86 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q84 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl) q85
   have q87 := @Cash.Proof.aLeaf ℝ q5 q24 (⟨0, 5, 0⟩) (⟨3, 0, 1⟩) (⟨0, 7, 1⟩) rfl
   let q88 := Cash.Proof.leaf ⟨0, 7, 1⟩ q24
   have q89 := Cash.Proof.left0 _ _ _ _ _ q87 (@Cash.Proof.aj ℝ q5 q88 q74)
   have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (Cash.Proof.node q88 q74)
   have q92 := @Cash.Proof.cLeaf ℝ q5 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := @Cash.Proof.aLeaf ℝ q5 q24 (⟨1, 0, 1⟩) (⟨0, 7, 1⟩) (⟨0, 3, 0⟩) rfl
   let q94 := Cash.Proof.leaf ⟨0, 3, 0⟩ q24
   have q95 := Cash.Proof.right0 _ _ _ _ _ q93 (@Cash.Proof.aj ℝ q5 q94 q74)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 q95 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q94 q74))
   have q99 := fun (q1 : ¬(2 * q3 + 2 * C.ε) * (2 * C.ε) ≤ 20 * C.ε * C.R) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q77 := (Cash.Proof.hmul _ _ _ _ _ q69 (@Cash.Proof.hpos ℝ q5
     (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q70 q75 q76) :); have q91 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q77 q86 (Cash.Proof.left1 _ _ _ _ _ q89 q90) :);
     have q97 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q52 q91 q96 :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q97 (@Cash.Proof.both ℝ _ _ _ q94 q74 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q98 :)
   exact Classical.byContradiction q99)

end Chart

def second : Ultrafilter ℕ := Ultrafilter.of atTop

lemma second_top : second.toFilter ≤ atTop := Ultrafilter.of_le _

def Atlas.double (M : Atlas S) : Ultrafilter (Chart S × ℕ) :=
  M.u.bind (fun C => second.map (Prod.mk C))

abbrev Atlas.f (M : Atlas S) := M.double.toFilter

lemma Atlas.ev (M : Atlas S) {p : Chart S × ℕ → Prop} :
    (∀ᶠ i in M.f, p i) ↔ ∀ᶠ C in M.u.toFilter, ∀ᶠ n in second.toFilter, p (C,n) := Iff.rfl


namespace Atlas
variable (M : Atlas S)

lemma eventually {p : Chart S × ℕ → Prop}
    (h : ∀ C, ∀ᶠ n in atTop, p (C,n)) : ∀ᶠ i in M.f, p i :=
  M.ev.mpr (.of_forall fun C => (h C).filter_mono second_top)

lemma snd : Tendsto Prod.snd M.f atTop :=
  fun _ h => M.eventually (fun _ => h)

lemma fst : Tendsto Prod.fst M.f M.u :=
  fun _ h => M.ev.mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

lemma ready (x : S.Site) : ∀ᶠ i in M.f, i.1.Ready x :=
  (M.fst.eventually (M.hidden x.1)).mono fun _ h _ => h

lemma tendsto {g : Chart S × ℕ → ℝ} {r}
    (h : ∀ C, Tendsto (fun n => g (C,n)) atTop (𝓝 r)) : Tendsto g M.f (𝓝 r) :=
  fun _ hs => M.eventually (fun C => (h C).eventually hs)

lemma vanish (g : Chart S → ℝ) :
    Tendsto (fun i => g i.1 / N i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := g C)).div_atTop large_N

lemma shift : Tendsto (fun i => i.1.shift i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := 10*C.R)).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp large_N)

end Atlas

structure Trail (S : Scene) (a : Air K) (c : ℝ) where
  p (C : Chart S) (n : ℕ) : LocalPrice C a c n
  sound (C : Chart S) : ∀ᶠ n in atTop, C.Sound (p C n).dist (η n)


namespace Trail
variable {a : Air K} {c : ℝ} (T : Trail S a c)

lemma cool_chart (C : Chart S) :
    ∃ W : Finset C.Site → ℝ, ∃ p : Price W (trivAV a.L),
      C.Sound p.d 0 ∧ ∀ x y, Tendsto (fun n => (T.p C n).dist x y) second (𝓝 (p.d x y)) := by
  have ev := (T.sound C).filter_mono second_top
  have hb (x : C.Site) : ∃ B, ∀ᶠ n in second.toFilter, (T.p C n).dist (.inl C.L) x ≤ B := by
    cases x with
    | inl x =>
      refine ⟨C.d C.L x + C.ε, ev.mono (fun n h => ?_)⟩
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := QPrice.dist (T.p C n) (Sum.inl (Chart.L C)) (Sum.inl x)
       let q3 := C.d (Chart.L C) x
       let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q5 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q6
       let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
       let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
       let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q7 (@Cash.Proof.aj ℝ q4 q9 q10)
       have q12 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
       have q15 := @Cash.Proof.both ℝ _ q9 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q12 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       let q16 := q2 - q3
       let q17 := |q16|
       let q18 := Cash.Proof.pre q17 1 Cash.Proof.eps
       let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
       have q20 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.node q14 q19)
       have q21 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q19 q14) q20
       have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q17) (@Cash.Proof.normNeg _ q4 _ _ _ q11 q15) q21
       have q23 := @And.right (0 ≤ |q16|) (q16 ≤ |q16| ∧ -q16 ≤ |q16| ∧ (|q16| = q16 ∨ |q16| = -q16)) (@Cash.Rules.abs_rule ℝ q4 q16)
       have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.left q23)
       let q25 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
       have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q27 := Cash.Proof.both _ _ _ _ _ _ _ q26 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
       have q28 := @Cash.Proof.ajs ℝ q4 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
       have q29 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 C.ε) q28
       have q30 := @Cash.Proof.aj ℝ q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
       have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)) q10
       have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q29 q27) (Cash.Proof.right0 _ _ _ _ _ q30 q31)
       have q34 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q35 := @Cash.Proof.normNeg ℝ _ q17 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (@Cash.Proof.normAtom ℝ q4 q17) q34
       have q36 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
       have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C.ε) q35 q36
       have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 (Chart.Sound.visible h (Chart.L C) x)
       have q41 := fun (q1 : ¬q2 ≤ q3 + C.ε) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hadd _ _ _ _ _ q33 q38 (@Cash.Proof.both ℝ _ _ q10 _ _ q9 _ _
         (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ q25 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.aj ℝ _ q10 _) (@Cash.Proof.aj ℝ _ q9 _)) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q39
         (@Cash.Proof.both ℝ _ _ _ q9 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.both ℝ _ q14 q19 q10 _ _ _ _ q6 q34 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
       exact Classical.byContradiction q41)
    | inr x =>
      refine ⟨x+C.R+1, ?_⟩
      filter_upwards [ev,(small_η.mono_left second_top).eventually
        (ge_mem_nhds zero_lt_one)] with n h hn
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := QPrice.dist (T.p C n) (Sum.inl (Chart.L C)) (Sum.inr x)
       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q4 := Cash.Proof.pre (η n) 1 Cash.Proof.eps
       have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (η n)) q5
       have q7 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q6 q7
       have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 hn
       let q10 := Cash.Proof.pre x.val 1 Cash.Proof.eps
       let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
       let q12 := Cash.Proof.pre C.R 1 Cash.Proof.eps
       let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
       have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x.val) (@Cash.Proof.normAtom ℝ q3 C.R) (@Cash.Proof.ajs ℝ q3 q11 q13)
       have q15 := @Cash.Proof.ajs ℝ q3 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q13) q11
       have q17 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q15 q16)
       have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q19 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q21 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       let q23 := Cash.Proof.pre q2 1 Cash.Proof.eps
       let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
       have q25 := @Cash.Proof.ajs ℝ q3 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q24
       have q27 := @Cash.Proof.aj ℝ q3 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
       let q28 := Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
       have q29 := @Cash.Proof.aj ℝ q3 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
       have q30 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q25 q27) q29
       have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q17 q22) q30
       have q33 := Cash.Proof.normAdd _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q3 (η n)) (@Cash.Proof.left1 ℝ _ q13 q11 _ _ _ (@Cash.Proof.aj ℝ _ q11 _) (@Cash.Proof.aj ℝ _ q13 _))
       have q34 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
       have q36 := @Cash.Proof.normNeg ℝ _ q2 q24 q35 (@Cash.Proof.normAtom ℝ q3 q2) q34
       let q37 := Cash.Proof.node q35 q13
       let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
       let q39 := Cash.Proof.node q11 q38
       have q40 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q13 q35) (@Cash.Proof.aj ℝ q3 q37 q39)
       have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q33 q36 q40) (Chart.Sound.left h x)
       have q42 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q43 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q44 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q34 q42) q43 q42
       have q45 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q46 := Cash.Proof.right0 _ _ _ _ _ q45 (@Cash.Proof.azl ℝ q3 q38)
       have q47 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38
       have q48 := @Cash.Proof.both ℝ _ q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q37 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38) q44 q46 q47
       have q49 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q18 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q52 := fun (q1 : ¬q2 ≤ x.val + C.R + 1) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9
         (Cash.Proof.hadd _ _ _ _ _ q32 q41 q48) q50 :); (Cash.Proof.hfalse q51 :)
       exact Classical.byContradiction q52)
  have tk : Tendsto (fun n => c / date n) second (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)).mono_left second_top
  obtain ⟨W,p,t⟩ := cool a.arch second (T.p C) tk _ hb


  have u := small_η.mono_left second_top
  refine ⟨W,p,⟨?_,?_,?_,?_⟩,t⟩
  · exact fun x y => le_of_tendsto ((t ..).sub_const _).abs (ev.mono fun _ h => h.visible x y)
  · exact fun x y => le_of_tendsto_of_tendsto ((t ..).sub_const _).abs
      (u.const_mul _) (ev.mono fun _ h => h.core x y)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (u.const_add _) (ev.mono fun _ h => h.left x)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (((t ..).sub_const _).add u)
      (ev.mono fun _ h => h.right x)

variable (M : Atlas S)

lemma hidden_near [Price.Geometry] (x : S.Site) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (.inl (i.1.visible x)))
      M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => M.ev.mpr ?_
  filter_upwards [M.hidden x.1,M.precise (δ^2/30) (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
                                                       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                       have q4 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 δ)
                                                       have q5 := Cash.Proof.preB δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                       have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                                       have q7 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 29⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                       have q8 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 30) q7
                                                       have q9 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre δ 2 Cash.Proof.eps)
                                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 29⟩) (⟨1, 0, 29⟩) q9 rfl
                                                       have q11 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q4 q6) q8 q10
                                                       have q12 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (δ ^ 2) 30) q11
                                                       have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre δ 2 Cash.Proof.eps) (⟨1, 0, 29⟩) (⟨0, 1, 29⟩) rfl
                                                       have q14 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 29⟩ (Cash.Proof.pre δ 2 Cash.Proof.eps))
                                                       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q12 q13) q14
                                                       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                       have q18 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q17 q18
                                                       have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 hδ
                                                       have q21 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q20 q20 q6) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 29⟩) rfl) q10
                                                       have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre δ 2 Cash.Proof.eps) (⟨0, 1, 29⟩) (⟨1, 0, 29⟩) rfl
                                                       have q24 := fun (q1 : ¬0 < δ ^ 2 / 30) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :);
                                                         have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q21 q22 :); (Cash.Proof.hfalse q23 :)
                                                       exact Classical.byContradiction q24))] with C h hid
  obtain ⟨_,p,hp,t⟩ := T.cool_chart C
  refine (t _ _) (U := Metric.ball 0 δ) (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  have hi := C.near p hp x (fun _ => h)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2
   let q2 := Price.d p (Chart.name C x) (Sum.inl (Chart.visible C x))
   let q3 := q2 - 0
   let q4 := |q3|
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q10 := |q3|
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q11 (@Cash.Proof.azr ℝ q6 q8)
   let q13 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q14
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q17 := Cash.Proof.normSub _ _ _ _ _ q12 q15 (@Cash.Proof.aj ℝ q6 q8 q16)
   have q19 := fun (q9 : q10 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q9
   have q21 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q21) q15 (@Cash.Proof.aj ℝ q6 q22 q16)
   have q25 := fun (q20 : q10 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q20
   have q26 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q3))
   have q28 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q28
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q29 (@Cash.Proof.aj ℝ _ _ _)
   have q33 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
   have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q11 q33
   have q35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 hδ
   have q40 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q42 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   let q44 := Cash.Proof.pre q2 2 Cash.Proof.eps
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   let q46 := Cash.Proof.pre q4 1 q7
   have q47 := @Cash.Proof.aj ℝ q6 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
   have q48 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 rfl
   have q50 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
   let q52 := Cash.Proof.pre q4 2 Cash.Proof.eps
   let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q54 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q53
   have q55 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q47) (Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q54) (@Cash.Proof.both ℝ _ q45 _ q53 _ _ _ _ (@Cash.Proof.aj ℝ _ q45 q53) (@Cash.Proof.cLeaf ℝ _ q46 _ _ rfl)
     (@Cash.Proof.azr ℝ _ _))
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q57 := @Cash.Proof.preR ℝ _ δ q13 Cash.Proof.eps q13 1 (@Cash.Proof.epsR ℝ q6 q13)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 (@Eq.refl Bool true)
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q60 := Cash.Proof.pre δ 1 q13
   let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   have q62 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.aj ℝ q6 q59 q61)
   have q63 := @Cash.Proof.preL ℝ _ δ Cash.Proof.eps q13 q13 1 (@Cash.Proof.epsL ℝ q6 q13)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := Cash.Proof.preB δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   let q67 := Cash.Proof.pre δ 2 Cash.Proof.eps
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) q61 q68 (Cash.Proof.node q68 q61) q64 q66
     (@Cash.Proof.ajs ℝ q6 q61 q68)
   have q70 := @Cash.Proof.aLeaf ℝ q6 q60 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q71 := Cash.Proof.leaf ⟨0, 2, 0⟩ q60
   have q72 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q59 q68) q71
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q59 q68) q70 q72
   have q74 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q62 q69 q73)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q44) (@Eq.refl Bool true)
   let q76 := Cash.Proof.leaf ⟨1, 0, 1⟩ q44
   let q78 := Cash.Proof.node q76 q59
   have q79 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q76 q59) (@Cash.Proof.aj ℝ q6 q78 q68)
   have q80 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q78 q68) q71
   have q82 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre C.ε 1 Cash.Proof.eps)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q82 rfl
   have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 20) (@Cash.Proof.normAtom ℝ q6 C.ε) q83
   have q85 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (Cash.Proof.preL C.ε _ _ _ 1 q85) rfl
   have q87 := Cash.Proof.normMul _ _ _ _ _ q84 (@Cash.Proof.normAtom ℝ q6 C.R) q86
   have q88 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q2)
   have q89 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q91 := @Cash.Proof.normNeg ℝ _ (q2 ^ 2) q45 q90 (Cash.Proof.powDouble _ _ _ _ q88 q41) q89
   let q92 := Cash.Proof.pre C.ε 1 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
   have q93 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨20, 0, 0⟩ q92) q90
   have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q87 q91 q93) hi
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨3, 0, 1⟩) (⟨30, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
   have q97 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3, 1⟩ q44) (Cash.Proof.leaf ⟨30, 0, 0⟩ q92)
   have q98 := Cash.Proof.hmul _ _ _ _ _ q94 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97)
   have q99 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
   have q100 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 δ)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨30, 0, 0⟩) (⟨1, 0, 29⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q103 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 30) q102
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 29⟩) (⟨1, 0, 29⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
   have q105 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q100 q101) q103 q104
   have q106 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (δ ^ 2) 30) q105
   have q107 := @Cash.Proof.cLeaf ℝ q6 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C.ε _ _ _ 1 q85) rfl
   have q109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) (@Cash.Proof.normAtom ℝ q6 C.R) q108
   have q110 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 29⟩ q67) (Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
   have q111 := Cash.Proof.normSub _ _ _ _ _ q106 (Cash.Proof.normNeg _ _ _ q109 q107) q110
   have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 hid
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 29⟩) (⟨30, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
   have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ _ q68 _)
   have q116 := Cash.Proof.hmul _ _ _ _ _ q112 (@Cash.Proof.hpos ℝ q6 (⟨30, 0, 0⟩) rfl) q115
   have q117 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q98 q116 (@Cash.Proof.left1 ℝ _ _ _ _ q68 _ (@Cash.Proof.right1 ℝ _ q68 _ _ _ q68 (@Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q68))
     (@Cash.Proof.aj ℝ _ _ q68))
   have q118 := @Cash.Proof.aLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q119 := @Cash.Proof.aLeaf ℝ q6 q44 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
   let q120 := Cash.Proof.node q90 q59
   have q121 := @Cash.Proof.left0 ℝ _ q76 q59 (Cash.Proof.leaf ⟨0, 3, 1⟩ q44) q90 q120 q119 (@Cash.Proof.aj ℝ q6 q90 q59)
   let q122 := Cash.Proof.leaf ⟨2, 0, 0⟩ q67
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q118 (@Cash.Proof.aj ℝ q6 q120 q122)
   have q124 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q120 q122) q71
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 rfl
   have q128 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q60) (@Eq.refl Bool true)
   have q132 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ q67) (Cash.Proof.leaf ⟨2, 0, 0⟩ q60)
   have q135 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q89 q135 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q147 := @Cash.Proof.aj ℝ q6 q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q150 := @Cash.Proof.mulL ℝ _ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q8 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)) q41 q149 q47
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) (@Eq.refl Bool true)
   let q153 := Cash.Proof.leaf ⟨2, 0, 0⟩ q46
   have q154 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q44) q153
   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q149 q56 (@Cash.Proof.ajs ℝ _ _ q59)
   have q158 := @Cash.Proof.aLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q159 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q45 q59) q153
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q45 q59) q158 q159
   have q161 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q47) q157 q160
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q44) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q52) (@Eq.refl Bool true)
   have q165 := @Cash.Proof.mulL ℝ _ q45 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90 q53 (Cash.Proof.node q90 q53) q163 q164 (@Cash.Proof.aj ℝ q6 q90 q53)
   have q166 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q90 q53) (Cash.Proof.leaf ⟨0, 2, 0⟩ q46)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
   have q169 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q35 q35 q101) (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 2⟩) rfl) q168
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 29⟩) (⟨20, 0, 0⟩) (⟨2, 0, 2⟩) (@Cash.Proof.epsR ℝ q6 q67) rfl
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q6 q92) rfl
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ _ _ _)
   have q173 := Cash.Proof.hmul _ _ _ _ _ q112 (@Cash.Proof.hpos ℝ q6 (⟨20, 0, 0⟩) rfl) q172
   have q174 := @Cash.Proof.aLeaf ℝ q6 q67 (⟨1, 0, 2⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) rfl
   let q175 := Cash.Proof.leaf ⟨0, 20, 0⟩ q92
   have q176 := Cash.Proof.right0 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q6 q68 q175)
   have q177 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q169 q173 q176
   have q179 := @Cash.Proof.aLeaf ℝ q6 q44 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q181 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q44) q59 q90 q53 q45 Cash.Proof.z q45 q179 q180 (@Cash.Proof.azr ℝ q6 q45)
   have q182 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q183 := Cash.Proof.node q122 q175
   have q184 := @Cash.Proof.right0 ℝ _ q68 q175 q68 q122 q183 q118 (@Cash.Proof.aj ℝ q6 q122 q175)
   have q185 := Cash.Proof.both _ _ _ _ _ _ _ q182 q184 (@Cash.Proof.azl ℝ q6 q183)
   have q186 := Cash.Proof.both _ _ _ _ _ _ _ q181 q185 (@Cash.Proof.aj ℝ q6 q45 q183)
   have q187 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q45 q183) q71
   have q189 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q191 := @Cash.Proof.left0 ℝ _ q122 q175 (Cash.Proof.leaf ⟨0, 2, 0⟩ q67) Cash.Proof.z q175 q190 (@Cash.Proof.azl ℝ q6 q175)
   have q192 := @Cash.Proof.left1 ℝ _ q45 q183 (Cash.Proof.leaf ⟨0, 2, 0⟩ q67) q175 (Cash.Proof.node q45 q175) q191 (@Cash.Proof.aj ℝ q6 q45 q175)
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ q192 q189 (@Cash.Proof.azr ℝ q6 (Cash.Proof.node q45 q175))
   have q198 := fun (q1 : ¬q4 < δ) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (Cash.Proof.negLT _ _ _ q1) :); have q129 := (Cash.Proof.hmul _ _ _ _ _ q35 q31 (Cash.Proof.mulR _ _ _ _ _ _ q126 q127 q128) :);
     have q133 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q129 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q132) :); have q138 := (fun (q5 : Cash.Proof.Holds Cash.Proof.Kind.gt q8) =>
     have q32 := (Cash.Proof.hadd _ _ _ _ _ q5 q31 (@Cash.Proof.right0 ℝ _ _ _ q8 _ _ (@Cash.Proof.aj ℝ _ q8 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q32 q35 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :); have q38 := (fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q22 q16)) => have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q36
     (@Cash.Proof.both ℝ _ q22 q16 q8 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q37 :) :); have q39 := (Or.resolve_right (Or.imp q19 q25
     (And.right q26)) q38 :); have q77 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q45 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q76 (Cash.Proof.hmul _ _ _ _ _ q5 q5 q41) (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q75 :);
     have q81 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q77 q74 (Cash.Proof.right0 _ _ _ _ _ q79 q80) :); have q125 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q117 (Cash.Proof.left0 _ _ _ _ _ q123 q124) :);
     have q134 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q125 q133 (@Cash.Proof.both ℝ _ _ q71 _ _ q120 _ q120 (@Cash.Proof.left1 ℝ _ q120 q122 _ _ q120 (@Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ q120)) (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q120)) :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q39 q55) q134 q136 :);
     (Cash.Proof.hfalse q137 :) :); have q196 := (fun (q139 : Cash.Proof.Holds Cash.Proof.Kind.ge q22) => have q141 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hadd ℝ _ _ _ q22 _ _ q139 q31
     (@Cash.Proof.right0 ℝ _ _ _ q22 _ _ (@Cash.Proof.aj ℝ _ q22 _) (@Cash.Proof.aj ℝ _ _ _))) q35 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q143 := (fun
     (q140 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q8 q16)) => have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q140 q141 (@Cash.Proof.both ℝ _ q8 q16 q22 _ _ _ _ q21 (@Cash.Proof.cLeaf ℝ _ q13 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q142 :) :); have q144 := (Or.resolve_left (Or.imp q19 q25 (And.right q26)) q143 :); have q148 := (Cash.Proof.heqMul _ _ _ q144
     (Cash.Proof.mulL _ _ _ _ _ _ q145 q146 q147) :); have q155 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q148 q150) (Cash.Proof.mulL _ _ _ _ _ _ q151 q152 q154) :); have q156 := (Cash.Proof.hadd _ _ _ _ _ q155 q74
     (@Cash.Proof.right0 ℝ _ _ q71 _ _ _ (@Cash.Proof.both ℝ _ _ q153 q59 q68 _ _ _ (@Cash.Proof.aj ℝ _ _ q59) (@Cash.Proof.aj ℝ _ q153 q68) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q71)) :); have q167 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heqMul _ _ _ q148 q161) (Cash.Proof.mulL _ _ _ _ _ _ q165 q162 q166) :); have q178 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q177 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q188 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q156 q178 (Cash.Proof.left0 _ _ _ _ _ q186 q187) :);
     have q194 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q188 q133 q193 :); have q195 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q94 q194 (@Cash.Proof.both ℝ _ q90 _ q45 q175 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q195 :) :);
     (Or.elim (@Cash.Proof.branchStrong ℝ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q138 q196 :)
   exact Classical.byContradiction q198)


lemma sound_ev : ∀ᶠ i in M.f, i.1.Sound (T.p i.1 i.2).dist (η i.2) :=
  M.eventually T.sound

lemma step [Price.Geometry] {x y : S.Site} {r} (h : Scene.Step x y r) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (i.1.name y))
      M.f (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hd := ge_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                              let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              have q4 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                              have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q4
                              let q6 := Cash.Proof.pre δ 1 Cash.Proof.eps
                              have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                              have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q5 q7
                              have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                              have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 δ 4) q8) q9
                              have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 3⟩ q6)
                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                              have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                              have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                              have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q14 q15
                              have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hδ
                              have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q7
                              have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                              have q21 := fun (q1 : ¬0 < δ / 4) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :);
                                (Cash.Proof.hfalse q20 :)
                              exact Classical.byContradiction q21) : 0 < δ/4)
  filter_upwards [T.sound_ev M, M.fst.eventually (M.visible x), M.fst.eventually (M.visible y),
    (T.hidden_near M x).eventually hd, (T.hidden_near M y).eventually hd,
    M.fst.eventually (M.precise (δ/4) (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                           let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have q4 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                           have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 4) q4
                                           let q6 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                           have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                           have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q5 q7
                                           have q9 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                           have q10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 δ 4) q8) q9
                                           have q11 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 3⟩ q6)
                                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q10 q11
                                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                           have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                           have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q14 q15
                                           have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 hδ
                                           have q18 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q7
                                           have q19 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                           have q21 := fun (q1 : ¬0 < δ / 4) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                             have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q18 q19 :); (Cash.Proof.hfalse q20 :)
                                           exact Classical.byContradiction q21)))]
  rintro ⟨C,n⟩ hp hx hy h1 h2 hr
  have ex := C.exact_d (C.visible x) (C.visible y) r
    (by rw [C.visible_val x hx,C.visible_val y hy]; exact h)
  have hi := hp.visible (C.visible x) (C.visible y)
  dsimp only at *
  rw [ex] at hi
  rw [Real.dist_eq]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := T.p C n
   let q3 := QPrice.dist q2 (Chart.name C x) (Chart.name C y)
   let q4 := q3 - r
   let q5 := |q4|
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := QPrice.dist q2 (Sum.inl (Chart.visible C x)) (Sum.inl (Chart.visible C y))
   let q8 := q7 - r
   let q9 := |q8|
   let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q11
   let q13 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
   have q14 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) q12 q14
   have q16 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ q15 hi
   let q18 := |q4|
   have q19 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 r) q19
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q20 (@Cash.Proof.ajs ℝ _ _ _)
   let q22 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q23 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q23
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   let q27 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q29 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q25 q26) q28
   have q30 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q25 q26) q29
   have q32 := fun (q17 : q18 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q24 q30) q17
   have q34 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q38 := @Cash.Proof.both ℝ _ q25 q28 q36 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q34 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q39 := Cash.Proof.node q36 q26
   have q40 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q36 q26) (@Cash.Proof.aj ℝ q6 q39 q37)
   have q41 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q21 q38) q24 q40
   have q43 := fun (q33 : q18 = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 q33
   have q44 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q4))
   let q46 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q47
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q48 (@Cash.Proof.ajs ℝ q6 q28 q49)
   have q51 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @Cash.Proof.both ℝ _ q49 q28 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q51 q35 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q53 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q37 q49 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q55 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q50 q52) q54
   let q56 := q3 - q7
   let q57 := |q56|
   let q58 := Cash.Proof.pre q57 1 Cash.Proof.eps
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := @Cash.Proof.aj ℝ q6 q49 (Cash.Proof.node q28 q59)
   have q61 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q59 q28) q60
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q57) q55 q61
   have q63 := @And.right (0 ≤ |q56|) (q56 ≤ |q56| ∧ -q56 ≤ |q56| ∧ (|q56| = q56 ∨ |q56| = -q56)) (@Cash.Rules.abs_rule ℝ q6 q56)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (And.left (And.right q63))
   have q65 := Cash.Proof.hadd _ _ _ _ _ q64 q16 (@Cash.Proof.left1 ℝ _ q49 _ _ _ _ (@Cash.Proof.both ℝ _ q28 q59 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q28 _) (@Cash.Proof.ajs ℝ _ q59 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q49 _))
   have q66 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q66
   have q68 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.R) q67 q68
   have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (@Chart.big S C)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q72 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre C.R 1 Cash.Proof.eps)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q72 rfl
   have q74 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre C.R 1 Cash.Proof.eps))
   have q75 := Cash.Proof.hmul _ _ _ _ _ q70 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q71 q73 q74)
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q77 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) q76 q77
   have q79 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 (@Chart.pos S C)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 q13) rfl
   have q81 := Cash.Proof.preL C.R _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q13)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q81 rfl
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q80 q82 (@Cash.Proof.ajs ℝ _ _ _)
   have q84 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q75 q79 q83
   let q85 := Cash.Proof.pre C.R 1 q13
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q88 := Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@Cash.Proof.aj ℝ _ _ _)
   have q89 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q84 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q88
   have q90 := @QPrice.dist_comm (Chart.Site C) a.L a.field a.v a.na (c / Nat.cast (date n)) q2
   have q91 := @QPrice.dist_triangle (Chart.Site C) a.L a.field a.v a.na (c / Nat.cast (date n)) q2
   have q92 := pair_diff _ q90 q91 (Chart.name C x) (Chart.name C y) (Sum.inl (Chart.visible C x)) (Sum.inl (Chart.visible C y))
   let q93 := QPrice.dist q2 (Chart.name C x) (Sum.inl (Chart.visible C x))
   let q94 := QPrice.dist q2 (Chart.name C y) (Sum.inl (Chart.visible C y))
   let q95 := Cash.Proof.pre q93 1 Cash.Proof.eps
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   let q97 := Cash.Proof.pre q94 1 Cash.Proof.eps
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q99 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q93) (@Cash.Proof.normAtom ℝ q6 q94) (@Cash.Proof.aj ℝ q6 q96 q98)
   have q100 := @Cash.Proof.cLeaf ℝ q6 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q102 := @Cash.Proof.normNeg ℝ _ q57 q59 q101 (@Cash.Proof.normAtom ℝ q6 q57) q100
   have q103 := @Cash.Proof.aj ℝ q6 q96 (Cash.Proof.node q98 q101)
   have q104 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q98 q101) q103
   have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q99 q102 q104) q92
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q107 := Cash.Proof.hmul _ _ _ _ _ q79 (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q106
   have q108 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 q107 (@Cash.Proof.left1 ℝ _ q96 _ _ _ _ (@Cash.Proof.left1 ℝ _ q98 q101 _ _ _ (@Cash.Proof.ajs ℝ _ q101 _) (@Cash.Proof.aj ℝ _ q98 _)) (@Cash.Proof.aj ℝ _ q96 _))
   let q109 := Cash.Proof.leaf ⟨2, 0, 0⟩ q85
   have q110 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q112 := Cash.Proof.node q111 q101
   have q113 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨3, 0, 0⟩ q13) q101 (Cash.Proof.leaf ⟨0, 4, 0⟩ q13) q111 q112 q110 (@Cash.Proof.aj ℝ q6 q111 q101)
   let q114 := Cash.Proof.node q109 q98
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q109 q98) q113 (@Cash.Proof.aj ℝ q6 q114 q112)
   have q116 := @Cash.Proof.aj ℝ q6 q96 (Cash.Proof.node q114 q112)
   have q117 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q89 q108 (Cash.Proof.right1 _ _ _ _ _ q115 q116)
   have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q8 _ _ (@Cash.Proof.normSub ℝ _ q7 r _ q25 _ (@Cash.Proof.normAtom ℝ q6 q7) q20 (@Cash.Proof.ajs ℝ _ _ q25)) (@Cash.Proof.both ℝ _ q25 _ q36 q49 _ _ _ q34 q47
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.both ℝ _ q36 q49 q25 _ _ _ _ q19 q51 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
   have q119 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) q118 (@Cash.Proof.ajs ℝ _ _ _)
   have q120 := @And.right (0 ≤ |q8|) (q8 ≤ |q8| ∧ -q8 ≤ |q8| ∧ (|q8| = q8 ∨ |q8| = -q8)) (@Cash.Rules.abs_rule ℝ q6 q8)
   have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q119 (And.left (And.right q120))
   let q122 := Cash.Proof.pre δ 1 Cash.Proof.eps
   have q123 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q123
   have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q124 (@Cash.Proof.aj ℝ _ _ _)
   have q128 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q130 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 4) q129
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q6 q122) rfl
   have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 δ) q130 q131
   have q133 := @Cash.Proof.cLeaf ℝ q6 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q135 := @Cash.Proof.normNeg ℝ _ q94 q98 q134 (@Cash.Proof.normAtom ℝ q6 q94) q133
   have q136 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 3⟩ q122) q134
   have q137 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 4) q132) q135 q136
   have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q137 h2
   have q139 := @Cash.Proof.cLeaf ℝ q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
   have q141 := @Cash.Proof.normNeg ℝ _ q93 q96 q140 (@Cash.Proof.normAtom ℝ q6 q93) q139
   have q142 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 3⟩ q122) q140
   have q143 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 4) q132) q141 q142
   have q144 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q143 h1
   have q145 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.ε) (@Cash.Proof.normAtom ℝ q6 C.R) (@Cash.Proof.mLeaf ℝ _ q13 _ q85 _ _ _ (@Cash.Proof.preR ℝ _ _ q13 _ q13 1
     (@Cash.Proof.epsR ℝ q6 q13)) rfl)) q145
   have q147 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 δ 4) q132) q146 (@Cash.Proof.ajs ℝ _ _ _)
   have q148 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q147 hr
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q85) rfl
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q122) rfl
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@Cash.Proof.aj ℝ _ _ _)
   have q152 := Cash.Proof.hmul _ _ _ _ _ q148 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q151
   have q153 := @Cash.Proof.aLeaf ℝ q6 q122 (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) (⟨3, 0, 3⟩) rfl
   let q154 := Cash.Proof.leaf ⟨0, 2, 0⟩ q85
   have q155 := @Cash.Proof.aj ℝ q6 q154 (Cash.Proof.leaf ⟨3, 0, 3⟩ q122)
   have q156 := @Cash.Proof.aj ℝ q6 q140 (Cash.Proof.node q154 (Cash.Proof.leaf ⟨3, 0, 3⟩ q122))
   have q157 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q153 q155) q156
   have q158 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q144 q152 q157
   have q159 := @Cash.Proof.aLeaf ℝ q6 q122 (⟨1, 0, 3⟩) (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) rfl
   let q160 := Cash.Proof.node q154 q134
   have q161 := @Cash.Proof.aj ℝ q6 q160 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122)
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q134 q154) q159 q161
   have q163 := @Cash.Proof.aj ℝ q6 q140 (Cash.Proof.node q160 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122))
   have q164 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q138 q158 (Cash.Proof.right1 _ _ _ _ _ q162 q163)
   let q165 := Cash.Proof.node q25 q140
   let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   let q167 := Cash.Proof.node q166 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
   have q168 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q25 q140) (@Cash.Proof.aj ℝ q6 q165 q167)
   have q169 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q170 := @Cash.Proof.right1 ℝ _ q160 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) (Cash.Proof.leaf ⟨0, 1, 0⟩ q122) Cash.Proof.z q160 q169 (@Cash.Proof.azr ℝ q6 q160)
   let q171 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q172 := Cash.Proof.left1 _ _ _ _ _ q170 (@Cash.Proof.aj ℝ q6 q171 q160)
   have q173 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q165 q167) (Cash.Proof.node q171 q160)
   have q175 := @Cash.Proof.cLeaf ℝ q6 q85 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q175 q133 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q177 := @Cash.Proof.left0 ℝ _ q114 q112 q160 Cash.Proof.z q112 q176 (@Cash.Proof.azl ℝ q6 q112)
   let q178 := Cash.Proof.node q171 q112
   have q179 := @Cash.Proof.right1 ℝ _ q171 q160 (Cash.Proof.node q114 q112) q112 q178 q177 (@Cash.Proof.aj ℝ q6 q171 q112)
   have q180 := Cash.Proof.right1 _ _ _ _ _ q139 (@Cash.Proof.azr ℝ q6 q25)
   have q181 := @Cash.Proof.right0 ℝ _ q165 q167 q96 q25 (Cash.Proof.node q25 q167) q180 (@Cash.Proof.aj ℝ q6 q25 q167)
   have q182 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q25 q167) q178
   have q184 := @Cash.Proof.right1 ℝ _ q166 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q49 Cash.Proof.z q166 q51 (@Cash.Proof.azr ℝ q6 q166)
   have q185 := Cash.Proof.right1 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q6 q25 q166)
   have q186 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ q186 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q188 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q189 := @Cash.Proof.left1 ℝ _ q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q171 Cash.Proof.z q28 q188 (@Cash.Proof.azr ℝ q6 q28)
   have q190 := Cash.Proof.both _ _ _ _ _ _ _ q189 q187 (@Cash.Proof.azr ℝ q6 q28)
   have q191 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q25 q166) q28
   have q196 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q57 q56 q59 _ _ (@Cash.Proof.normAtom ℝ q6 q57) (Cash.Proof.normNeg _ _ _ q50 q52) (@Cash.Proof.right1 ℝ _ _ q37 q59 _ _ (@Cash.Proof.ajs ℝ _ q59 q37)
     (@Cash.Proof.aj ℝ _ _ _))) (And.left q63)
   have q198 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q9) (@Cash.Proof.normNeg ℝ _ q8 _ _ (@Cash.Proof.normSub ℝ _ q7 r _ q25 _ (@Cash.Proof.normAtom ℝ q6 q7) q20 (@Cash.Proof.ajs ℝ _ _ q25))
     (@Cash.Proof.both ℝ _ q25 _ q36 q49 _ _ _ q34 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))) (@Cash.Proof.ajs ℝ _ q171 _)
   have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q198 (And.left q120)
   have q202 := Cash.Proof.right1 _ _ _ _ _ q139 (@Cash.Proof.azr ℝ q6 q36)
   let q203 := Cash.Proof.node q166 q49
   have q204 := Cash.Proof.right0 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q6 q36 q203)
   have q205 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q36 q203) q178
   have q207 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q208 := @Cash.Proof.both ℝ _ q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q166 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q207 q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q209 := Cash.Proof.both _ _ _ _ _ _ _ q34 q208 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q210 := Cash.Proof.right1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q6 q111)
   have q211 := @Cash.Proof.right1 ℝ _ q171 q112 q59 q111 (Cash.Proof.node q171 q111) q210 (@Cash.Proof.aj ℝ q6 q171 q111)
   have q212 := Cash.Proof.both _ _ _ _ _ _ _ q209 q211 (@Cash.Proof.azl ℝ q6 (Cash.Proof.node q171 q111))
   have q215 := fun (q1 : ¬q5 < δ) => have q126 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q125 (Cash.Proof.negLT _ _ _ q1) :); have q127 := (Cash.Proof.hadd _ _ _ _ _ q121 q126 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.left1 ℝ _ q25 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q25 _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q127 q164
     (Cash.Proof.both _ _ _ _ _ _ _ q168 q172 q173) :); have q183 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q117 q174 (Cash.Proof.both _ _ _ _ _ _ _ q181 q179 q182) :);
     have q192 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q65 q183 (Cash.Proof.both _ _ _ _ _ _ _ q185 q190 q191) :); have q194 := (fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q39 q37)) =>
     have q193 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q192 (@Cash.Proof.both ℝ _ q39 q37 _ q28 _ _ _ (@Cash.Proof.both ℝ _ q36 q26 q25 q166 _ _ _ q19 (@Cash.Proof.cLeaf ℝ _ q22 _ _ rfl) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q53
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q193 :) :); have q195 := (Or.resolve_right (Or.imp q32 q43 (And.right q44)) q194 :); have q197 := (Cash.Proof.hadd _ _ _ _ _ q195 q196 (@Cash.Proof.both ℝ _ _ q28 _ _ _ q59 _
     (@Cash.Proof.left1 ℝ _ q25 q26 _ _ _ (@Cash.Proof.aj ℝ _ q26 _) (@Cash.Proof.aj ℝ _ q25 _)) (@Cash.Proof.right0 ℝ _ q37 q59 q28 _ q59 q35 (@Cash.Proof.azl ℝ _ q59)) (@Cash.Proof.aj ℝ _ _ q59)) :);
     have q200 := (Cash.Proof.hadd _ _ _ _ _ q199 q126 (@Cash.Proof.both ℝ _ _ q171 q166 _ _ _ _ (@Cash.Proof.left1 ℝ _ q36 q49 q166 _ _ (@Cash.Proof.ajs ℝ _ q49 q166) (@Cash.Proof.aj ℝ _ q36 _)) (@Cash.Proof.aj ℝ _ q171 _)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q201 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q200 q164 (@Cash.Proof.both ℝ _ _ _ q140 _ _ _ _ (@Cash.Proof.left0 ℝ _ q36 _ q140 _ _ (@Cash.Proof.aj ℝ _ q36 q140)
     (@Cash.Proof.aj ℝ _ _ _)) q172 (@Cash.Proof.aj ℝ _ _ _)) :); have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q117 q201 (Cash.Proof.both _ _ _ _ _ _ _ q204 q179 q205) :);
     have q213 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q197 q206 q212 :); have q214 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q213 (@Cash.Proof.both ℝ _ _ _ q171 q111 _ _ _ q188 q186
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q214 :)
   exact Classical.byContradiction q215)


end Trail

lemma close_limit {ι : Type*} {l : Filter ι} {f g b : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ b i) : Tendsto f l (𝓝 x) := by
  have t := (squeeze_zero_norm' (f := fun i => f i - g i) h hb).add hg
  simpa using t

namespace Trail

variable {a : Air K} {c : ℝ} (T : Trail S a c)

abbrev Index (S : Scene) := Chart S × ℕ

def mark (i : Index S) : a.State S c := a.mark i.1 i.2 (T.p i.1 i.2)

abbrev Also (S : Scene) (a : Air K) (c : ℝ) :=
  (i : Index S) → QPrice S.Site a.v a.na (c / date i.2)

def state (q : Also S a c) (i : Index S) : a.State S c :=
  ⟨date i.2,date_pos _,q i⟩

variable {M : Atlas S} {q : Also S a c}

def Close (M : Atlas S) (q : Also S a c) :=
  ∀ᶠ i in M.f, i.1.Close i.2 (T.p i.1 i.2) (q i)


lemma close_exists [Price.Geometry] [NumberField K] (M : Atlas S) (hv : Valid a c) :
    ∃ q, T.Close M q := by
  have ultra : a.na = true → IsNonarchimedean a.v := by
    cases hv with
    | base => exact fun _ => trivAV_ultra _
    | place w =>
      cases w with
      | arch => intro h; contradiction
      | fin e =>
        have na (F : Type) [NormedField F] [IsUltrametricDist F] :
            IsNonarchimedean (NormedField.toAbsoluteValue F) :=
          fun x y => IsUltrametricDist.norm_add_le_max x y
        exact fun _ => na (Cp e.1)
  have ex (C : Chart S) (n) :
      ∃ q, C.Sound (T.p C n).dist (η n) → C.Close n (T.p C n) q := by
    by_cases h : C.Sound (T.p C n).dist (η n)
    · obtain ⟨q,hq⟩ := C.relocate n _ h ultra (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ qi2
                                                   let q2 : ℝ := Nat.cast (date n)
                                                   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                   have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                                   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q4 q5
                                                   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Valid.nn _ _ qi2 _ _ hv)
                                                   have q10 := fun (q8 : 0 ≤ q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                     (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q8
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
                                                   have q32 := fun (q1 : ¬0 ≤ c / q2) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :);
                                                     have q31 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q26 q30 q28 :); (Cash.Proof.hfalse q31 :)
                                                   exact Classical.byContradiction q32))
      exact ⟨q,fun _ => hq⟩
    · exact ⟨(T.p C n).pull C.name, fun hp => (h hp).elim⟩
  choose q h using ex
  exact ⟨fun i => q i.1 i.2,(T.sound_ev M).mono fun i => h i.1 i.2⟩

lemma fits [Price.Geometry] (hq : T.Close M q) :
    Good (M.double.map (state q)).toFilter := by
  change Good (map (state q) M.f)
  refine ⟨tendsto_map'_iff.mpr (large_date.comp M.snd), ?_, ?_, ?_⟩
  · intro x y r h
    rw [tendsto_map'_iff]
    have lim : Tendsto (fun i => 2*i.1.shift i.2) M.f (𝓝 0) := by
      simpa using M.shift.const_mul 2
    exact close_limit (T.step M h) lim (by
      filter_upwards [hq,M.ready x,M.ready y] with i hi hx hy
      exact hi.dist hx hy)

  · intro h R
    rw [eventually_map]
    filter_upwards [hq,M.fst.eventually (M.large (R+1))] with i hi he x hx y hy
    have hr : R+1 ≤ i.1.R := he
    exact hi.core h x (by constructor <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) qq3
                                              have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq6 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                              have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) (Cash.Proof.normNeg _ _ _ qq4 qq5) qq6
                                              have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (And.left hx)
                                              have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq9
                                              have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq11
                                              have qq13 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                              have qq16 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq3 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) qq17
                                              have qq19 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                              have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq18 qq19
                                              have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 hr
                                              have qq22 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                              have qq23 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                              have qq24 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq25 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                              have qq26 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq16 qq23) qq24 qq25
                                              have qq28 := Cash.Proof.both _ _ _ _ _ _ _ qq3 qq9 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              have qq30 := fun (qq1 : ¬-i.1.R ≤ x) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq12 qq10 qq13) (Cash.Proof.negLE _ _ _ qq1) :);
                                                have qq15 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                have qq27 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq15 qq21 (Cash.Proof.left0 _ _ _ _ _ qq26 qq22) :); have qq29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq27 qq28 :);
                                                (Cash.Proof.hfalse qq29 :)
                                              exact Classical.byContradiction qq30)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) qq3
                                              have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                              have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) qq4 qq5
                                              have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 (And.right hx)
                                              have qq8 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq8
                                              have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq9 (@Cash.Proof.ajs ℝ _ _ _)
                                              have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq12 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq11 qq12 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 x) (Cash.Proof.normNeg _ _ _ qq10 qq13) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                (@Cash.Proof.aj ℝ _ _ _))
                                              have qq16 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq16 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)) qq17
                                              have qq19 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                              have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq18 qq19
                                              have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 hr
                                              have qq22 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq23 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                              have qq24 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
                                              have qq25 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq8 qq23) qq24
                                              have qq26 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)))
                                              have qq28 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq29 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq28 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                              have qq31 := fun (qq1 : ¬x ≤ i.1.R - 1) => have qq15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq14 (Cash.Proof.negLE _ _ _ qq1) :); have qq27 := (Cash.Proof.hadd _ _ _ _ _ qq15 qq21
                                                (Cash.Proof.both _ _ _ _ _ _ _ qq25 qq22 qq26) :); have qq30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq27 qq29 :); (Cash.Proof.hfalse qq30 :)
                                              exact Classical.byContradiction qq31)))
      y (by constructor <;> (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) qq3
                                have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq6 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (Cash.Proof.normNeg _ _ _ qq4 qq5) qq6
                                have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 (And.left hy)
                                have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq9
                                have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq11
                                have qq13 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                have qq16 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq3 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) qq17
                                have qq19 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                  (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq18 qq19
                                have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 hr
                                have qq22 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                have qq23 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have qq24 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq25 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have qq26 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq16 qq23) qq24 qq25
                                have qq28 := Cash.Proof.both _ _ _ _ _ _ _ qq3 qq9 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                have qq30 := fun (qq1 : ¬-i.1.R ≤ y) => have qq14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq12 qq10 qq13) (Cash.Proof.negLE _ _ _ qq1) :);
                                  have qq15 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl) qq14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                  have qq27 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq15 qq21 (Cash.Proof.left0 _ _ _ _ _ qq26 qq22) :); have qq29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq27 qq28 :);
                                  (Cash.Proof.hfalse qq29 :)
                                exact Classical.byContradiction qq30)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) qq3
                                have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) qq4 qq5
                                have qq7 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.ge _ _ _ qq6 (And.right hy)
                                have qq8 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq2) qq8
                                have qq10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq9 (@Cash.Proof.ajs ℝ _ _ _)
                                have qq11 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq12 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq13 := Cash.Proof.both _ _ _ _ _ _ _ qq11 qq12 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 y) (Cash.Proof.normNeg _ _ _ qq10 qq13) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                have qq16 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre R 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq16 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ R _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 R) (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.ajs ℝ _ _ _)) qq17
                                have qq19 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i.1.R 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                  (Cash.Proof.pre R 1 Cash.Proof.eps)))
                                have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 i.1.R) qq18 qq19
                                have qq21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq20 hr
                                have qq22 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre i.1.R 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq23 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps))
                                have qq24 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps))
                                have qq25 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq8 qq23) qq24
                                have qq26 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre R 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre y 1 Cash.Proof.eps)))
                                have qq28 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre y 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have qq29 := Cash.Proof.both _ _ _ _ _ _ _ qq16 qq28 (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                                have qq31 := fun (qq1 : ¬y ≤ i.1.R - 1) => have qq15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq14 (Cash.Proof.negLE _ _ _ qq1) :); have qq27 := (Cash.Proof.hadd _ _ _ _ _ qq15 qq21
                                  (Cash.Proof.both _ _ _ _ _ _ _ qq25 qq22 qq26) :); have qq30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq27 qq29 :); (Cash.Proof.hfalse qq30 :)
                                exact Classical.byContradiction qq31)))
  · intro x y
    rw [tendsto_map'_iff]
    apply squeeze_zero_norm' _ (M.vanish (fun C => (20*C.R + 2)*8))
    filter_upwards [hq,T.sound_ev M,
      M.fst.eventually (M.hidden x),M.fst.eventually (M.hidden y)]
    rintro ⟨C,n⟩ hi hp hx hy
    have h1 := hi.dist (x := S.core x) (y := S.core y) (fun _ => hx) (fun _ => hy)
    dsimp only at *
    rw [C.name_core _ hx,C.name_core _ hy] at h1
    have h2 := hp.core ⟨x,hx⟩ ⟨y,hy⟩
    dsimp only at h2
    have ey : |(q (C,n)).dist (S.core x) (S.core y) - dist x y| ≤ 2*C.shift n + 2*η n := by
      rw [Real.dist_eq]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 _
       let qq2 := QPrice.dist (q (C, n)) (Scene.core S x) (Scene.core S y)
       let qq3 := qq2 - |x - y|
       let qq4 := |qq3|
       have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let qq8 := |qq3|
       let qq9 := Cash.Proof.pre |x - y| 1 Cash.Proof.eps
       have qq10 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (|x - y|)) qq10
       let qq12 := Cash.Proof.pre qq2 1 Cash.Proof.eps
       let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
       let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
       have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq11 (@Cash.Proof.aj ℝ qq7 qq13 qq14)
       let qq16 := Cash.Proof.pre qq4 1 Cash.Proof.eps
       have qq17 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq17
       let qq19 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
       let qq20 := Cash.Proof.node qq19 qq13
       have qq21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq13 qq19) (@Cash.Proof.aj ℝ qq7 qq20 qq14)
       have qq23 := fun (qq6 : qq8 = qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq15 qq18 qq21) qq6
       have qq25 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq26 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       let qq28 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
       let qq29 := Cash.Proof.node qq19 qq28
       let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
       have qq31 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq28 qq19) (@Cash.Proof.aj ℝ qq7 qq29 qq30)
       have qq32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq15 qq27) qq18 qq31
       have qq34 := fun (qq24 : qq8 = -qq3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq32 qq24
       have qq35 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq7 qq3))
       let qq37 := QPrice.dist (T.p C n) (Sum.inr ⟨x, hx⟩) (Sum.inr ⟨y, hy⟩)
       let qq38 := qq37 - |x - y|
       let qq39 := |qq38|
       let qq40 := Cash.Proof.pre qq37 1 Cash.Proof.eps
       let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
       have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq37) qq11 (@Cash.Proof.aj ℝ qq7 qq41 qq14)
       have qq43 := @Cash.Proof.cLeaf ℝ qq7 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
       have qq45 := @Cash.Proof.both ℝ _ qq41 qq14 qq44 qq30 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq43 qq26 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       let qq46 := Cash.Proof.pre qq39 (nat_lit 1) Cash.Proof.eps
       let qq47 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq46
       have qq48 := @Cash.Proof.aj ℝ qq7 qq44 (Cash.Proof.node qq30 qq47)
       have qq49 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq47 qq30) qq48
       have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq39) (Cash.Proof.normNeg _ _ _ qq42 qq45) qq49
       have qq51 := @And.right (0 ≤ |qq38|) (qq38 ≤ |qq38| ∧ -qq38 ≤ |qq38| ∧ (|qq38| = qq38 ∨ |qq38| = -qq38)) (@Cash.Rules.abs_rule ℝ qq7 qq38)
       have qq52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 (And.left qq51)
       let qq53 := Cash.Proof.pre (η n) 1 Cash.Proof.eps
       have qq54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq53) rfl
       have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 2) (@Cash.Proof.normAtom ℝ qq7 (η n)) qq54
       let qq56 := Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps
       have qq57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq56) rfl
       have qq58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 2) (@Cash.Proof.normAtom ℝ qq7 (Chart.shift C n)) qq57
       let qq59 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq56
       let qq60 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq53
       have qq61 := Cash.Proof.normAdd _ _ _ _ _ qq58 qq55 (@Cash.Proof.ajs ℝ qq7 qq59 qq60)
       have qq62 := @Cash.Proof.cLeaf ℝ qq7 qq53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq63 := @Cash.Proof.cLeaf ℝ qq7 qq56 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have qq64 := Cash.Proof.both _ _ _ _ _ _ _ qq62 qq63 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) (Cash.Proof.normNeg _ _ _ qq61 qq64) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       let qq68 := QPrice.dist (q (C, n)) (Scene.core S x) (Scene.core S y) - qq37
       let qq69 := |qq68|
       have qq70 := @Cash.Proof.cLeaf ℝ qq7 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq71 := @Cash.Proof.both ℝ _ qq13 qq44 qq28 qq41 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq25 qq70 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       have qq72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq37) qq43
       have qq73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq72 (@Cash.Proof.aj ℝ qq7 qq13 qq44)
       let qq74 := Cash.Proof.pre qq69 1 Cash.Proof.eps
       let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq74
       have qq76 := @Cash.Proof.aj ℝ qq7 qq28 (Cash.Proof.node qq41 qq75)
       have qq77 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq75 qq41) qq76
       have qq78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq69) (Cash.Proof.normNeg _ _ _ qq73 qq71) qq77
       have qq79 := @And.right (0 ≤ |qq68|) (qq68 ≤ |qq68| ∧ -qq68 ≤ |qq68| ∧ (|qq68| = qq68 ∨ |qq68| = -qq68)) (@Cash.Rules.abs_rule ℝ qq7 qq68)
       have qq80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq78 (And.left qq79)
       have qq81 := @Cash.Proof.cLeaf ℝ qq7 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq82 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq46
       have qq83 := @Cash.Proof.normNeg ℝ _ qq39 qq47 qq82 (@Cash.Proof.normAtom ℝ qq7 qq39) qq81
       have qq84 := Cash.Proof.normSub _ _ _ _ _ qq55 qq83 (@Cash.Proof.aj ℝ qq7 qq60 qq82)
       have qq85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq84 h2
       have qq86 := @Cash.Proof.cLeaf ℝ qq7 qq74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq87 := @Cash.Proof.normNeg ℝ _ qq69 qq75 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq74) (@Cash.Proof.normAtom ℝ qq7 qq69) qq86
       have qq88 := @Cash.Proof.aj ℝ qq7 qq59 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq74)
       have qq89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq58 qq87 qq88) h1
       have qq90 := Cash.Proof.hadd _ _ _ _ _ qq85 qq89 (@Cash.Proof.left1 ℝ _ qq60 qq82 _ _ _ (@Cash.Proof.right1 ℝ _ qq59 _ qq82 _ _ (@Cash.Proof.aj ℝ _ qq82 _) (@Cash.Proof.aj ℝ _ qq59 _)) (@Cash.Proof.aj ℝ _ qq60 _))
       have qq91 := @Cash.Proof.right1 ℝ _ qq82 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq74) qq75 Cash.Proof.z qq82 qq86 (@Cash.Proof.azr ℝ qq7 qq82)
       have qq92 := Cash.Proof.right1 _ _ _ _ _ qq91 (@Cash.Proof.aj ℝ qq7 qq59 qq82)
       let qq93 := Cash.Proof.node qq59 qq82
       have qq94 := Cash.Proof.left1 _ _ _ _ _ qq92 (@Cash.Proof.aj ℝ qq7 qq41 qq93)
       have qq95 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq28 qq60) (Cash.Proof.node qq41 qq93)
       have qq96 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq28 qq60) qq94 qq95
       have qq97 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq80 qq90 qq96
       have qq98 := @Cash.Proof.cLeaf ℝ qq7 qq53 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have qq99 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq98 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       have qq100 := @Cash.Proof.cLeaf ℝ qq7 qq56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have qq101 := @Cash.Proof.right0 ℝ _ qq59 qq82 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq56) Cash.Proof.z qq82 qq100 (@Cash.Proof.azl ℝ qq7 qq82)
       have qq102 := Cash.Proof.left1 _ _ _ _ _ qq101 (@Cash.Proof.aj ℝ qq7 qq14 qq82)
       let qq103 := Cash.Proof.node qq14 qq82
       have qq104 := Cash.Proof.right1 _ _ _ _ _ qq102 (@Cash.Proof.aj ℝ qq7 qq41 qq103)
       have qq105 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.node qq41 qq103)
       have qq110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq39 _ qq47 _ _ (@Cash.Proof.normAtom ℝ qq7 qq39) (@Cash.Proof.normNeg ℝ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq42 qq45)
         (@Cash.Proof.both ℝ _ qq44 qq30 qq41 qq14 _ _ _ qq70 qq10 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))) (@Cash.Proof.right1 ℝ _ qq41 qq14 qq47 _ _ (@Cash.Proof.ajs ℝ _ qq47 qq14) (@Cash.Proof.aj ℝ _ qq41 _))) (And.left (And.right qq51))
       have qq112 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq113 := Cash.Proof.both _ _ _ _ _ _ _ qq112 qq43 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       have qq114 := @Cash.Proof.normNeg ℝ _ (-qq68) (Cash.Proof.node qq28 qq41) (Cash.Proof.node qq13 qq44) (Cash.Proof.normNeg _ _ _ qq73 qq71) qq113
       have qq115 := @Cash.Proof.aj ℝ qq7 qq13 (Cash.Proof.node qq44 qq75)
       have qq116 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq75 qq44) qq115
       have qq117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq69) qq114 qq116
       have qq118 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq117 (And.left (And.right qq79))
       have qq119 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq118 qq90 (@Cash.Proof.both ℝ _ qq13 _ qq60 _ _ _ _ (@Cash.Proof.aj ℝ _ qq13 qq60) (@Cash.Proof.left1 ℝ _ qq44 qq75 _ qq93 _ qq92 (@Cash.Proof.aj ℝ _ qq44 qq93))
         (@Cash.Proof.aj ℝ _ _ _))
       have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq112 qq98 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
       let qq121 := Cash.Proof.node qq30 qq82
       have qq122 := @Cash.Proof.left1 ℝ _ qq30 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq56) qq93 qq82 qq121 qq101 (@Cash.Proof.aj ℝ qq7 qq30 qq82)
       have qq123 := Cash.Proof.right1 _ _ _ _ _ qq122 (@Cash.Proof.aj ℝ qq7 qq44 qq121)
       have qq124 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.node qq44 qq121)
       have qq129 := fun (qq1 : ¬qq4 ≤ 2 * Chart.shift C n + 2 * η n) => have qq66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq65 (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :); have qq108 := (fun (qq36 : Cash.Proof.Holds Cash.Proof.Kind.eq
         (Cash.Proof.node qq20 qq14)) => have qq67 := (Cash.Proof.hadd _ _ _ _ _ qq36 qq66 (@Cash.Proof.both ℝ _ qq20 qq14 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq19 qq13 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq16 _ _ rfl) (@Cash.Proof.aj ℝ _ qq13 _)
         (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq14 _) (@Cash.Proof.aj ℝ _ _ _)) :); have qq106 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq67 qq97 (Cash.Proof.both _ _ _ _ _ _ _ qq99 qq104 qq105) :);
         have qq107 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq52 qq106 (@Cash.Proof.both ℝ _ qq44 _ qq41 qq103 _ _ _ qq70 (@Cash.Proof.both ℝ _ qq30 qq47 qq14 qq82 _ _ _ qq10 qq81 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z))
         (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq107 :) :); have qq127 := (fun (qq109 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq29 qq30)) => have qq111 := (Cash.Proof.hadd _ _ _ _ _ qq109 qq66
         (@Cash.Proof.both ℝ _ qq29 qq30 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq19 qq28 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq16 _ _ rfl) (@Cash.Proof.aj ℝ _ qq28 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ qq30 _) (@Cash.Proof.aj ℝ _ _ _)) :);
         have qq125 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq111 qq119 (Cash.Proof.both _ _ _ _ _ _ _ qq120 qq123 qq124) :); have qq126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq110 qq125
         (@Cash.Proof.both ℝ _ qq41 _ qq44 qq121 _ _ _ qq43 (@Cash.Proof.both ℝ _ qq14 qq47 qq30 qq82 _ _ _ qq26 qq81 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq126 :) :);
         (Or.elim (Or.imp qq23 qq34 (And.right qq35)) qq108 qq127 :)
       exact Classical.byContradiction qq129)
    simp only [Function.comp_apply,state,Real.norm_eq_abs,abs_mul]
    have ln := Real.log_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                    let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    have qq3 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast (date n))) qq3
                                    have qq5 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (date n)) 1 Cash.Proof.eps))
                                    have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) qq4 qq5
                                    have qq8 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have qq9 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ qq2) (@Cash.Proof.normOne ℝ qq2) qq8
                                    have qq10 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq11 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ qq9 qq10
                                    have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast (date n))) qq11 (@Cash.Proof.ajs ℝ _ _ _)
                                    have qq13 := @Cash.Proof.sendGap ℝ qq2 ℕ (Cash.embeddingNat ℝ) 0 (date n) rfl (date_pos n)
                                    have qq15 := fun (qq1 : @Not (@LE.le ℝ _ 1 (Nat.cast (date n)))) => have qq7 := (@Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ qq6 (Cash.Proof.negLE _ _ _ qq1) :);
                                      have qq14 := (Cash.Proof.hadd _ _ _ _ _ qq7 (Cash.Proof.certify _ _ _ _ qq12 qq13) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                                      (Cash.Proof.hfalse qq14 :)
                                    exact Classical.byContradiction qq15) : 1 ≤ (date n:ℝ))
    rw [abs_of_nonneg ln]
    apply (mul_le_mul ey (log_date n) ln (by (set_option backward.isDefEq.respectTransparency false in
                                              have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have qq4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                              have qq5 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (η n) 1 Cash.Proof.eps))
                                              have qq6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (η n)) qq4 qq5
                                              have qq7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq6 (ηpos n)
                                              have qq8 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (η n) 1 Cash.Proof.eps)
                                              have qq9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq8 rfl
                                              have qq10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 (η n)) qq9
                                              have qq11 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps)
                                              have qq12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq11 rfl
                                              have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 (Chart.shift C n)) qq12
                                              have qq14 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (η n) 1 Cash.Proof.eps))
                                              have qq15 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (η n) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have qq16 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq15 qq16 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                              have qq18 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq13 qq10 qq14) qq17
                                              have qq19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq18 (@Cash.Proof.azl ℝ _ _)
                                              have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (η n) 1 Cash.Proof.eps)
                                              have qq22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq21 rfl
                                              have qq23 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps)
                                              have qq24 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) qq23 rfl
                                              have qq25 := Cash.Proof.mulL _ _ _ _ _ _ qq22 qq24 (@Cash.Proof.aj ℝ _ _ _)
                                              have qq27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Chart.shift C n)) qq4 (@Cash.Proof.azr ℝ _ _)) (@Chart.shift_pos S C n)
                                              have qq28 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Chart.shift C n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have qq29 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (η n) 1 Cash.Proof.eps))
                                              have qq31 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (η n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have qq33 := fun (qq1 : ¬0 ≤ 2 * Chart.shift C n + 2 * η n) => have qq20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq19 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                have qq26 := (Cash.Proof.hmul _ _ _ _ _ qq20 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq25 :); have qq30 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq26 qq27
                                                (Cash.Proof.left1 _ _ _ _ _ qq28 qq29) :); have qq32 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq7 qq30 qq31 :); (Cash.Proof.hfalse qq32 :)
                                              exact Classical.byContradiction qq33))).trans
    unfold Chart.shift η
    have : 1 ≤ N n := by (set_option backward.isDefEq.respectTransparency false in
                          let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have qq3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq2) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z)
                          have qq4 := @Cash.Proof.azr ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                          have qq5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) qq3 qq4
                          have qq6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq5 (@Cash.Rules.natNonneg ℝ qq2 n)
                          have qq7 := @Cash.Proof.cLeaf ℝ qq2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq8 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                          have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Nat.cast n)) (@Cash.Proof.normOne ℝ qq2)
                            (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq2 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ qq7 qq8)
                          have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq13 := fun (qq1 : ¬1 ≤ N n) => have qq10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 (Cash.Proof.negLE _ _ _ qq1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq6 qq10 qq11) :)
                          exact Classical.byContradiction qq13)
    field_simp
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     let qq6 := Cash.Proof.pre (N n) 1 Cash.Proof.eps
     have qq7 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
     have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (N n)) qq5 qq7
     have qq9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq8 (Npos n)
     have qq10 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq10
     have qq12 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (N n)) qq11 qq12
     have qq14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq13 this
     have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq6) rfl
     have qq16 := Cash.Proof.preB (N n) _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
     let qq18 := Cash.Proof.pre (N n) 2 Cash.Proof.eps
     have qq19 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18)
     have qq20 := Cash.Proof.hmul _ _ _ _ _ qq9 qq14 (Cash.Proof.mulR _ _ _ _ _ _ qq15 qq17 qq19)
     let qq21 := Cash.Proof.pre C.R 1 Cash.Proof.eps
     have qq22 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq21) rfl
     have qq23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 10) (@Cash.Proof.normAtom ℝ qq4 C.R) qq22
     have qq24 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq4 (N n))
     have qq25 := Cash.Proof.preR (N n) _ _ _ 2 (@Cash.Proof.epsR ℝ qq4 qq21)
     have qq26 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) qq25 rfl
     have qq27 := Cash.Proof.normMul _ _ _ _ _ qq23 (Cash.Proof.powDouble _ _ _ _ qq24 qq17) qq26
     have qq28 := Cash.Proof.normAdd _ _ _ _ _ qq27 (@Cash.Proof.normOne ℝ qq4) (@Cash.Proof.ajs ℝ _ _ _)
     have qq29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq30 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (N n) 2 qq21)
     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) qq30 rfl
     have qq32 := Cash.Proof.mulR _ _ _ _ _ _ qq29 qq31 (@Cash.Proof.aj ℝ _ _ _)
     have qq33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq28 qq32
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq21) rfl
     have qq35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 C.R) (@Cash.Proof.normNat ℝ qq4 20) qq34
     have qq36 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨20, 0, 0⟩ qq21) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have qq37 := Cash.Proof.normAdd _ _ _ _ _ qq35 (@Cash.Proof.normNat ℝ qq4 2) qq36
     have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
     have qq39 := Cash.Proof.preL (N n) _ _ _ 2 (@Cash.Proof.epsL ℝ qq4 qq21)
     have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) qq39 rfl
     have qq41 := Cash.Proof.mulR _ _ _ _ _ _ qq38 qq40 (@Cash.Proof.ajs ℝ _ _ _)
     have qq42 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq24 qq17) qq37 qq41
     have qq43 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (N n) 2 qq21) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have qq44 := @Cash.Proof.cLeaf ℝ qq4 qq18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq46 := Cash.Proof.normSub _ _ _ _ _ qq33 (Cash.Proof.normNeg _ _ _ qq42 qq45) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ qq43 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq49 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq18) rfl
     have qq50 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq18)
     have qq53 := @Cash.Proof.cLeaf ℝ qq4 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq54 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq55 := Cash.Proof.both _ _ _ _ _ _ _ qq53 qq54 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq57 := fun (qq1 : ¬2 * (10 * C.R * N n ^ 2 + 1) ≤ N n ^ 2 * (C.R * 20 + 2)) => have qq47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq46 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq51 := (Cash.Proof.hmul _ _ _ _ _ qq47
       (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq48 qq49 qq50) :); have qq52 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq51 qq14 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq10
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq56 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq20 qq52 qq55 :); (Cash.Proof.hfalse qq56 :)
     exact Classical.byContradiction qq57)


lemma action_near (hq : T.Close M q) (m : Menu S K) (j : Option m.I) :
    Tendsto (fun i =>
      m.action a.σ (T.mark i) j - m.action a.σ (state q i) j) M.f (𝓝 0) := by
  cases j with
  | none => simp [Menu.action]
  | some j =>
    let g := m.card j
    obtain ⟨b,hb⟩ := g.format_date
    apply squeeze_zero_norm' _ (M.vanish (fun C => g.rate * (10*C.R) * b))
    filter_upwards [hq,M.snd.eventually hb,
      eventually_all.mpr (fun d => M.ready (g.site d))]
    rintro ⟨C,n⟩ hi hn h
    let r := g.round (date n)
    have hcost := hi.real r.lay (a.σ ∘ r.tensor) g.site h
    change ‖g.play _ _ - g.play _ _‖ ≤ _
    simp only [Card.play,mark,Air.mark,state,add_sub_add_left_eq_sub,← mul_sub,
      Real.norm_eq_abs,abs_mul,abs_of_pos g.pos]
    rw [abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (hcost.trans
      (mul_le_mul_of_nonneg_left hn (C.shift_pos n).le)) g.pos.le).trans
    dsimp only [Chart.shift]
    apply le_of_eq
    have := Npos n
    field_simp

lemma near (hq : T.Close M q) (m : Menu S K) :
    Tendsto (fun i => m.play a.σ (T.mark i) - m.play a.σ (state q i)) M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [eventually_all.mpr fun j =>
    Metric.tendsto_nhds.mp (T.action_near hq m j) (δ/2) (by (set_option backward.isDefEq.respectTransparency false in
                                                             have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have qq4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                                             have qq5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq3 2) qq4
                                                             let qq6 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                                             have qq7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq3 qq6) rfl
                                                             have qq8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 δ) qq5 qq7
                                                             have qq9 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                             have qq10 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 δ 2) qq8) qq9
                                                             have qq11 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq6)
                                                             have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq10 qq11
                                                             have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                                             have qq15 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                                             have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 δ) qq14 qq15
                                                             have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 hd
                                                             have qq18 := Cash.Proof.hmul _ _ _ _ _ qq17 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl) qq7
                                                             have qq19 := @Cash.Proof.cLeaf ℝ qq3 qq6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                             have qq21 := fun (qq1 : ¬δ / 2 > 0) => have qq13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq12 (Cash.Proof.negLT _ _ _ qq1) :);
                                                               have qq20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq13 qq18 qq19 :); (Cash.Proof.hfalse qq20 :)
                                                             exact Classical.byContradiction qq21))] with i hi
  simp only [Real.dist_eq,sub_zero] at *
  have left : m.play a.σ (T.mark i) ≤ m.play a.σ (state q i) + δ/2 :=
    ciSup_le (fun j => by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qqi1
                           let qq2 := Menu.action m a.σ (mark T i) j
                           let qq3 := Menu.play m a.σ (state q i)
                           have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let qq6 := Menu.action m a.σ (state q i) j
                           let qq7 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                           have qq8 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) qq8
                           let qq10 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                           let qq11 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                           have qq12 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) qq11
                           have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq9 qq12
                           have qq14 := @Cash.Proof.cLeaf ℝ qq5 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq15 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           let qq16 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
                           have qq17 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) qq11 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq16 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq14 qq15 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                           let qq18 := qq2 - qq6
                           let qq19 := |qq18|
                           let qq20 := Cash.Proof.pre qq19 1 Cash.Proof.eps
                           let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
                           have qq22 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) (Cash.Proof.node qq21 qq16)
                           have qq23 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq21 qq16) qq22
                           have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq19) (@Cash.Proof.normNeg _ qq5 _ _ _ qq13 qq17) qq23
                           have qq25 := @And.right (0 ≤ |qq18|) (qq18 ≤ |qq18| ∧ -qq18 ≤ |qq18| ∧ (|qq18| = qq18 ∨ |qq18| = -qq18)) (@Cash.Rules.abs_rule ℝ qq5 qq18)
                           have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq24 (And.left qq25)
                           have qq27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                           have qq28 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq5 2) qq27
                           have qq29 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre δ 1 Cash.Proof.eps)
                           have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq29 rfl
                           have qq31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 δ) qq28 qq30
                           have qq32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (Eq.trans (@Cash.Rules.div_rule ℝ qq5 δ 2) qq31) (@Cash.Proof.ajs ℝ _ _ _)
                           have qq33 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                           have qq34 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq35 := Cash.Proof.both _ _ _ _ _ _ _ qq33 qq34 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                           have qq36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (Cash.Proof.normNeg _ _ _ qq32 qq35) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have qq38 := @Cash.Proof.cLeaf ℝ qq5 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let qq39 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
                           have qq40 := @Cash.Proof.normNeg ℝ _ qq19 qq21 qq39 (@Cash.Proof.normAtom ℝ qq5 qq19) qq38
                           have qq41 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) qq39
                           have qq42 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq5 δ 2) qq31) qq40 qq41
                           have qq43 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq42 (hi j)
                           have qq44 := @Menu.le_play S K qqi1 a.L a.field a.v a.na c m a.σ (state q i) j
                           have qq45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq3 qq6 _ qq11 _ (@Cash.Proof.normAtom ℝ qq5 qq3) qq9 (@Cash.Proof.aj ℝ _ _ qq11)) qq44
                           let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps)
                           let qq47 := Cash.Proof.node qq39 qq11
                           have qq48 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq39 qq11) (@Cash.Proof.aj ℝ qq5 qq46 qq47)
                           have qq49 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.node qq46 qq47)
                           have qq50 := Cash.Proof.hadd _ _ _ _ _ qq43 qq45 (Cash.Proof.left1 _ _ _ _ _ qq48 qq49)
                           have qq53 := fun (qq1 : ¬qq2 ≤ qq3 + δ / 2) => have qq37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq36 (@Cash.Proof.negLE ℝ _ qq2 _ qq1) :);
                             have qq51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq37 qq50 (@Cash.Proof.both ℝ _ _ _ _ _ _ qq47 _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             (@Cash.Proof.right0 ℝ _ qq46 qq47 _ _ qq47 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ qq47)) (@Cash.Proof.aj ℝ _ _ qq47)) :); have qq52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq26 qq51
                             (@Cash.Proof.both ℝ _ _ _ _ qq47 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@Cash.Proof.both ℝ _ qq21 qq16 qq39 qq11 _ _ _ qq38 qq8 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z))
                             (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq52 :)
                           exact Classical.byContradiction qq53))
  have right : m.play a.σ (state q i) ≤ m.play a.σ (T.mark i) + δ/2 :=
    ciSup_le (fun j => by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qqi1
                           let qq2 := Menu.action m a.σ (state q i) j
                           let qq3 := Menu.play m a.σ (mark T i)
                           have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let qq6 := Menu.action m a.σ (mark T i) j
                           let qq7 := Cash.Proof.pre qq2 1 Cash.Proof.eps
                           have qq8 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) qq8
                           let qq10 := Cash.Proof.pre qq6 1 Cash.Proof.eps
                           let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                           let qq12 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
                           have qq13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) qq9 (@Cash.Proof.ajs ℝ qq5 qq11 qq12)
                           have qq14 := @Cash.Proof.cLeaf ℝ qq5 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq15 := @Cash.Proof.cLeaf ℝ qq5 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let qq16 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
                           have qq17 := @Cash.Proof.both ℝ _ qq12 qq11 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq16 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq14 qq15 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                           have qq18 := @Cash.Proof.cLeaf ℝ qq5 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq19 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7) qq16 qq12 qq11 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq8 qq18 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                           have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg _ qq5 _ _ _ qq13 qq17) qq19
                           let qq21 := qq6 - qq2
                           let qq22 := |qq21|
                           let qq23 := Cash.Proof.pre qq22 1 Cash.Proof.eps
                           let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
                           have qq25 := @Cash.Proof.aj ℝ qq5 qq12 (Cash.Proof.node qq24 qq11)
                           have qq26 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq24 qq11) qq25
                           have qq27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq22) qq20 qq26
                           have qq28 := @And.right (0 ≤ |qq21|) (qq21 ≤ |qq21| ∧ -qq21 ≤ |qq21| ∧ (|qq21| = qq21 ∨ |qq21| = -qq21)) (@Cash.Rules.abs_rule ℝ qq5 qq21)
                           have qq29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq27 (And.left (And.right qq28))
                           have qq30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                           have qq31 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq5 2) qq30
                           have qq32 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre δ 1 Cash.Proof.eps)
                           have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq32 rfl
                           have qq34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 δ) qq31 qq33
                           have qq35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (Eq.trans (@Cash.Rules.div_rule ℝ qq5 δ 2) qq34) (@Cash.Proof.ajs ℝ _ _ _)
                           have qq36 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                           have qq37 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq38 := Cash.Proof.both _ _ _ _ _ _ _ qq36 qq37 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                           have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq2) (Cash.Proof.normNeg _ _ _ qq35 qq38) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have qq41 := @Cash.Proof.cLeaf ℝ qq5 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let qq42 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq23
                           have qq43 := @Cash.Proof.normNeg ℝ _ qq22 qq24 qq42 (@Cash.Proof.normAtom ℝ qq5 qq22) qq41
                           have qq44 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) qq42
                           have qq45 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq5 δ 2) qq34) qq43 qq44
                           have qq46 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq45 (hi j)
                           have qq47 := @Menu.le_play S K qqi1 a.L a.field a.v a.na c m a.σ (mark T i) j
                           have qq48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq3 qq6 _ qq16 _ (@Cash.Proof.normAtom ℝ qq5 qq3) (@Cash.Proof.normNeg ℝ _ qq6 qq11 qq16 (@Cash.Proof.normAtom ℝ qq5 qq6) qq15)
                             (@Cash.Proof.aj ℝ _ _ qq16)) qq47
                           let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps)
                           let qq50 := Cash.Proof.node qq42 qq16
                           have qq51 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq42 qq16) (@Cash.Proof.aj ℝ qq5 qq49 qq50)
                           have qq52 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.node qq49 qq50)
                           have qq53 := Cash.Proof.hadd _ _ _ _ _ qq46 qq48 (Cash.Proof.left1 _ _ _ _ _ qq51 qq52)
                           have qq56 := fun (qq1 : ¬qq2 ≤ qq3 + δ / 2) => have qq40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq39 (@Cash.Proof.negLE ℝ _ qq2 _ qq1) :);
                             have qq54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq40 qq53 (@Cash.Proof.both ℝ _ _ _ _ _ _ qq50 _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                             (@Cash.Proof.right0 ℝ _ qq49 qq50 _ _ qq50 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ qq50)) (@Cash.Proof.aj ℝ _ _ qq50)) :); have qq55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq29 qq54
                             (@Cash.Proof.both ℝ _ qq12 _ _ qq50 _ _ _ qq14 (@Cash.Proof.both ℝ _ qq24 qq11 qq42 qq16 _ _ _ qq41 qq15 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq55 :)
                           exact Classical.byContradiction qq56))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   let qq2 := Menu.play m a.σ (mark T i)
   let qq3 := Menu.play m a.σ (state q i)
   let qq4 := qq2 - qq3
   let qq5 := |qq4|
   let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq8 := |qq4|
   let qq9 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq10 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) qq10
   let qq12 := Cash.Proof.pre qq2 1 Cash.Proof.eps
   let qq13 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
   let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
   have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq11 (@Cash.Proof.ajs ℝ qq7 qq13 qq14)
   let qq16 := Cash.Proof.pre qq5 1 Cash.Proof.eps
   have qq17 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq17
   let qq19 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
   let qq20 := Cash.Proof.node qq14 qq19
   have qq21 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq14 qq19) (@Cash.Proof.aj ℝ qq7 qq20 qq13)
   have qq23 := fun (qq6 : qq8 = qq4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq15 qq18 qq21) qq6
   have qq25 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq26 := @Cash.Proof.cLeaf ℝ qq7 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
   let qq28 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
   have qq29 := @Cash.Proof.both ℝ _ qq14 qq13 qq27 qq28 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq25 qq26 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq30 := Cash.Proof.node qq27 qq19
   have qq31 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq27 qq19) (@Cash.Proof.aj ℝ qq7 qq30 qq28)
   have qq32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ qq15 qq29) qq18 qq31
   have qq34 := fun (qq24 : qq8 = -qq4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq32 qq24
   have qq35 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq7 qq4))
   have qq37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq7 2) qq38
   let qq40 := Cash.Proof.pre δ 1 Cash.Proof.eps
   have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq40) rfl
   have qq42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 δ) qq39 qq41
   have qq43 := @Cash.Proof.aj ℝ qq7 qq27 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq40)
   have qq44 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq3) (Eq.trans (@Cash.Rules.div_rule ℝ qq7 δ 2) qq42) qq43
   have qq45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq26
   have qq46 := Cash.Proof.normSub _ _ _ _ _ qq44 qq45 (@Cash.Proof.left1 ℝ _ qq27 _ qq28 _ _ (@Cash.Proof.aj ℝ _ _ qq28) (@Cash.Proof.aj ℝ _ qq27 _))
   have qq47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq46 left
   have qq48 := @Cash.Proof.cLeaf ℝ qq7 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 δ) qq48
   have qq50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq49 (@Cash.Proof.aj ℝ _ _ _)
   have qq52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq53 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq40)
   have qq54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 δ) qq52 qq53
   have qq55 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq54 hd
   have qq56 := Cash.Proof.hmul _ _ _ _ _ qq55 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq41
   have qq58 := @Cash.Proof.right1 ℝ _ qq14 qq19 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) Cash.Proof.z qq14 qq17 (@Cash.Proof.azr ℝ qq7 qq14)
   have qq59 := @Cash.Proof.aLeaf ℝ qq7 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let qq60 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq40
   let qq61 := Cash.Proof.node qq60 qq13
   have qq62 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ qq40) qq13 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq40) qq60 qq61 qq59 (@Cash.Proof.aj ℝ qq7 qq60 qq13)
   have qq63 := Cash.Proof.both _ _ _ _ _ _ _ qq58 qq62 (@Cash.Proof.aj ℝ qq7 qq14 qq61)
   have qq68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq3 _ qq14 _ (@Cash.Proof.normAdd ℝ _ qq2 _ qq13 _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) (Eq.trans (@Cash.Rules.div_rule ℝ qq7 δ 2) qq42)
     (@Cash.Proof.ajs ℝ _ qq13 _)) qq11 (@Cash.Proof.ajs ℝ _ _ qq14)) right
   have qq73 := fun (qq1 : ¬qq5 < δ) => have qq51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq50 (Cash.Proof.negLT _ _ _ qq1) :); have qq66 := (fun (qq36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq20 qq13)) =>
     have qq57 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq56 qq36 (@Cash.Proof.right1 ℝ _ qq20 qq13 _ _ _ (@Cash.Proof.aj ℝ _ _ qq13) (@Cash.Proof.aj ℝ _ qq20 _)) :);
     have qq64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq51 qq57 qq63 :); have qq65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq47 qq64 (@Cash.Proof.both ℝ _ qq27 _ qq14 qq61 _ _ _ qq10
     (@Cash.Proof.both ℝ _ _ qq28 qq60 qq13 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq40 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq12 _ _ rfl) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq65 :) :);
     have qq71 := (fun (qq67 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node qq30 qq28)) => have qq69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq51 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ qq56 qq67
     (@Cash.Proof.right1 ℝ _ qq30 qq28 _ _ _ (@Cash.Proof.aj ℝ _ _ qq28) (@Cash.Proof.aj ℝ _ qq30 _))) (@Cash.Proof.both ℝ _ _ _ qq30 _ qq27 _ _ (@Cash.Proof.right1 ℝ _ qq27 qq19 _ _ qq27 qq17 (@Cash.Proof.azr ℝ _ qq27))
     (@Cash.Proof.right0 ℝ _ _ qq28 _ qq60 _ qq59 (@Cash.Proof.aj ℝ _ qq60 qq28)) (@Cash.Proof.aj ℝ _ qq27 _)) :); have qq70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq68 qq69 (@Cash.Proof.both ℝ _ qq14 _ qq27 _ _ _ _ qq25
     (@Cash.Proof.both ℝ _ _ qq13 qq60 qq28 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq40 _ _ rfl) qq26 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq70 :) :);
     (Or.elim (Or.imp qq23 qq34 (And.right qq35)) qq66 qq71 :)
   exact Classical.byContradiction qq73)

lemma representative [NumberField K] [Price.Geometry] (M : Atlas S) (h : Valid a c) :
    ∃ p : a.Rep S c, ∀ m : Menu S K,
      Tendsto (fun i => m.play a.σ (T.mark i)) M.f (𝓝 (m.eval a.σ p)) := by
  obtain ⟨q,hq⟩ := T.close_exists M h
  let p : a.Rep S c := ⟨_, T.fits hq⟩
  refine ⟨p,fun m => ?_⟩
  have t : Tendsto (fun i => m.play a.σ (state q i)) M.f (𝓝 (m.eval a.σ p)) :=
    tendsto_map'_iff.mp (m.tendsto a.σ p h.mode)
  simpa using (T.near hq m).add t

end Trail
end OAI.NumberTheory.RankCircuits.PF
