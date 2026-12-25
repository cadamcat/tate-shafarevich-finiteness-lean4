-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt
variable (X Y Z W : V.Pt)

theorem owe_bound {a : g.R} (hx : X.shift a ≤ Z) (hy : Y ≤ Z) :
    X.owe Y a ≤ Z.tr - Y.tr :=
  sub_le_sub (tr_mono (sup_le hx hy)) le_rfl

/-- Directed positive part is bounded by distance to any common upper. -/
theorem tail_bound {a : g.R} (hx : X.shift a ≤ Z) (hy : Y ≤ Z) :
    X.tail Y a ≤ Z.d Y := by
  rw [tail_eq]
  simpa only [inf_eq_right.mpr (sup_le hx hy),
      inf_eq_left.mpr (le_sup_right : Y ≤ X.shift a ⊔ Y)]
    using Z.d_inf Y (X.shift a ⊔ Y)

theorem owe_add (a b : g.R) :
    (X+Z).owe (Y+W) (a+b) ≤ X.owe Y a + Z.owe W b := by
  refine ((X+Z).owe_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans ?_
  · rw [show (X+Z).shift (a+b) = X.shift a + Z.shift b by (suffices q0 : ∀ (x y : Scale.R g), x + y + (a + b) = x + a + (y + b) from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Z (joint X Z)
                                                              have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Z (joint X Z)
                                                              have q3 := Joint.rep_shift _ (a + b) (Joint.rep_add _ q1 q2)
                                                              have q4 := Joint.rep_add _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ b q2)
                                                              have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                              exact Iff.mpr (Joint.rep_eq _ q3 q4) (@Joint.last _ A V X Z (joint X Z) _ q7)); intro _ _); 
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2
                                                                     let q2 := qi1 + qi2 + (a + b)
                                                                     let q3 := qi1 + a + (qi2 + b)
                                                                     have q5 := @Scale.instIsStrictOrderedRingR g
                                                                     let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                     have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                                       (@Cash.Proof.normAdd _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _
                                                                       (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                     have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q9 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                     have q11 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                     have q14 := Cash.Proof.both _ _ _ _ _ _ _ q10 q13 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1)
                                                                       (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ b)
                                                                       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)))
                                                                       (@Cash.Proof.normNeg _ q6 _ _ _ q7 q14) q14
                                                                     have q16 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q15 q4
                                                                     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a)
                                                                       (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _))
                                                                       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) q14
                                                                     have q20 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q18 q14) q17
                                                                     have q22 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                     have q23 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q22
                                                                     have q25 := fun (q21 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q21 q23 (@Cash.Proof.azl
                                                                       (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                                                                     have q28 := fun (q1 : ¬q2 = q3) => have q26 := (Or.resolve_left (Or.imp q16 q20 (Cash.Proof.neCases _ _ _ q1)) q25 :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q26
                                                                       (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                                                     exact Classical.byContradiction q28)]
    exact add_le_add_pt le_sup_left le_sup_left
  · rw [tr_add,tr_add,owe_eq,owe_eq]; (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Scale.instIsStrictOrderedRingR g
                                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                       have q4 := @Cash.Proof.normAtom (Scale.R g) q3 (tr (shift X a ⊔ Y))
                                       have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (tr (shift Z b ⊔ W))
                                       have q6 := Cash.Proof.normAdd _ _ _ _ _ q4 q5 (@Cash.Proof.ajs _ _ _ _)
                                       have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q8 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr W) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ _ _)) q9
                                       have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (tr (shift Z b ⊔ W)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (tr Y) 1 Cash.Proof.eps))
                                       have q12 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (tr (shift X a ⊔ Y)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (tr W) 1 Cash.Proof.eps))
                                       have q13 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (tr (shift Z b ⊔ W)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                         (tr Y) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (tr (shift X a ⊔ Y)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (tr W) 1 Cash.Proof.eps)))
                                       have q14 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q6 q10 (Cash.Proof.both _ _ _ _ _ _ _ q11 q12 q13)
                                       have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q4 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q7) (@Cash.Proof.ajs _ _ _ _))
                                         (@Cash.Proof.normSub _ _ _ _ _ _ _ q5 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q8) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) q12 q13)
                                       have q16 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr (shift Z b ⊔ W)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q17 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr Y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                       have q19 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr (shift X a ⊔ Y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q20 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (tr W) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                       have q22 := Cash.Proof.both _ _ _ _ _ _ _ q18 q21 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                       have q23 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q15 q22) q22
                                       have q26 := fun (q1 : ¬tr (shift X a ⊔ Y) + tr (shift Z b ⊔ W) - (tr Y + tr W) ≤ tr (shift X a ⊔ Y) - tr Y + (tr (shift Z b ⊔ W) - tr W)) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23
                                         (@Cash.Proof.negLE _ _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q24 (@Cash.Proof.hz (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q25 :)
                                       exact Classical.byContradiction q26)

theorem tail_add (a b : g.R) :
    (X+Z).tail (Y+W) (a+b) ≤ X.tail Y a + Z.tail W b := by
  refine ((X+Z).tail_bound _ ((X.shift a ⊔ Y) + (Z.shift b ⊔ W)) ?_
    (add_le_add_pt le_sup_right le_sup_right)).trans (d_add ..)
  rw [show (X+Z).shift (a+b) = X.shift a + Z.shift b by (suffices q0 : ∀ (x y : Scale.R g), x + y + (a + b) = x + a + (y + b) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Z (joint X Z)
                                                            have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Z (joint X Z)
                                                            have q3 := Joint.rep_shift _ (a + b) (Joint.rep_add _ q1 q2)
                                                            have q4 := Joint.rep_add _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ b q2)
                                                            have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                            exact Iff.mpr (Joint.rep_eq _ q3 q4) (@Joint.last _ A V X Z (joint X Z) _ q7)); intro _ _); 
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2
                                                                   let q2 := qi1 + qi2 + (a + b)
                                                                   let q3 := qi1 + a + (qi2 + b)
                                                                   have q5 := @Scale.instIsStrictOrderedRingR g
                                                                   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                   have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                                     (@Cash.Proof.normAdd _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _
                                                                     (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q9 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                   have q11 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q10 q13 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a)
                                                                     (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _))
                                                                     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.normNeg _ q6 _ _ _ q7 q14) q14
                                                                   have q16 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q15 q4
                                                                   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a)
                                                                     (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _))
                                                                     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) q14
                                                                   have q20 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q18 q14) q17
                                                                   have q22 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                   have q23 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q22
                                                                   have q25 := fun (q21 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q21 q23 (@Cash.Proof.azl
                                                                     (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                                                                   have q28 := fun (q1 : ¬q2 = q3) => have q26 := (Or.resolve_left (Or.imp q16 q20 (Cash.Proof.neCases _ _ _ q1)) q25 :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q26
                                                                     (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                                                   exact Classical.byContradiction q28)]
  exact add_le_add_pt le_sup_left le_sup_left

theorem owe_smul (a : g.R) {t : g.R} (h : 0 ≤ t) :
    (t • X).owe (t • Y) (t*a) = t * X.owe Y a := by
  (suffices q0 : ∀ (x y : Scale.R g), max (max t 0 * x - max t 0 * y + t * a) 0 = t * max (x - y + a) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_owe _ (t * a) (Joint.rep_smul _ t q1) (Joint.rep_smul _ t q2)
      have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
      exact Joint.stat_eq _ q3 (@Joint.stat_mul g _ _ _ _ _ _ _ X Y _ t _ _ (@Joint.stat_owe g A V X Y _ X Y _ _ a q1 q2)) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro x y)
  rw [max_eq_left h]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t * x - t * y + t * a
   let q3 := max q2 0
   let q4 := x - y + a
   let q5 := max q4 0
   let q6 := t * q5
   have q8 := @Scale.instIsStrictOrderedRingR g
   let q9 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
   let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q11 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q9 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 t) (@Cash.Proof.normAtom (Scale.R g) q9 q5) q12
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) q15
   let q17 := Cash.Proof.pre t 1 q10
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q20 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.aj (Scale.R g) q9 q18 q19)
   have q21 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q6) => Cash.Proof.certify _ _ _ _ q20 q7
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) (Cash.Proof.normNeg _ _ _ q13 q23) (@Cash.Proof.ajs (Scale.R g) q9 q24 q25)
   have q27 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q3) => Cash.Proof.certify _ _ _ _ q26 q22
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q31 := And.right (@Cash.Rules.max_rule (Scale.R g) q9 q4 0)
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (And.left q31)
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q9 q10)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q17) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q9) (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) q38 (@Cash.Proof.azr (Scale.R g) q9 q24)
   have q40 := And.right (@Cash.Rules.max_rule (Scale.R g) q9 q2 0)
   have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 (And.left q40)
   have q42 := @Cash.Proof.cLeaf (Scale.R g) q9 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := Cash.Proof.left1 _ _ _ _ _ q42 (@Cash.Proof.azr (Scale.R g) q9 q18)
   have q44 := @Cash.Proof.cLeaf (Scale.R g) q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q50 := Cash.Proof.pre y 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf (Scale.R g) q9 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 y) q51
   let q53 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q54 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 x) q52 q54
   let q56 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q57 := @Cash.Proof.ajs (Scale.R g) q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
   have q58 := Cash.Proof.normAdd _ _ _ _ _ q55 (@Cash.Proof.normAtom (Scale.R g) q9 a) q57
   have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5) q33
   have q60 := Cash.Proof.normSub _ _ _ _ _ q58 q59 (@Cash.Proof.left0 _ _ _ _ q30 _ _ (@Cash.Proof.ajs _ _ _ q30) (@Cash.Proof.aj _ _ _ _))
   have q62 := fun (q49 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 q49
   have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q9) q59 (@Cash.Proof.azl (Scale.R g) q9 q30)
   have q66 := fun (q63 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q64 q63
   have q68 := @Cash.Proof.cLeaf (Scale.R g) q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q10) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q56) rfl
   have q74 := @Cash.Proof.aj (Scale.R g) q9 q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q53) rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q50) rfl
   have q77 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
   have q78 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.node q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (Cash.Proof.leaf ⟨1, 0, 0⟩ q50))
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q72 q73 q74) (Cash.Proof.mulL _ _ _ _ _ _ q75 q76 q77) q78
   have q80 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q9 q56)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q35 q81 (@Cash.Proof.ajs _ _ q18 _)
   have q83 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q9 q53)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
   have q85 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q9 q50)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q87 := Cash.Proof.mulL _ _ _ _ _ _ q84 q86 (@Cash.Proof.ajs _ _ _ _)
   let q88 := Cash.Proof.pre t 1 q56
   let q89 := Cash.Proof.pre t 1 q50
   let q90 := Cash.Proof.pre t 1 q53
   have q91 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) q18) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (Cash.Proof.leaf ⟨0, 1, 0⟩ q90))
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q88) rfl
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ q93 q37 (@Cash.Proof.aj _ _ _ q25)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q89) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q9 q90) rfl
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj _ _ _ _)
   let q98 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
   have q99 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) q25) q98
   have q101 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q9 q53)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 t) (@Cash.Proof.normAtom (Scale.R g) q9 x) q102
   have q104 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q9 q50)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 t) (@Cash.Proof.normAtom (Scale.R g) q9 y) q105
   have q107 := @Cash.Proof.cLeaf (Scale.R g) q9 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := Cash.Proof.normSub _ _ _ _ _ q103 (Cash.Proof.normNeg _ _ _ q106 q107) (@Cash.Proof.ajs _ _ _ _)
   have q109 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q9 q56)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 t) (@Cash.Proof.normAtom (Scale.R g) q9 a) q110
   have q112 := Cash.Proof.normAdd _ _ _ _ _ q108 q111 (@Cash.Proof.ajs _ _ q98 _)
   have q113 := @Cash.Proof.cLeaf (Scale.R g) q9 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.cLeaf (Scale.R g) q9 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.cLeaf (Scale.R g) q9 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q113 q116 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) (Cash.Proof.normNeg _ _ _ q112 q117) (@Cash.Proof.right1 _ _ _ _ q24 _ _ (@Cash.Proof.ajs _ _ q24 _) (@Cash.Proof.aj _ _ _ _))
   have q119 := And.left (@Cash.Rules.max_rule (Scale.R g) q9 q2 0)
   have q120 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q118 q119
   have q124 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q18 q19)) => have q46 := (fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.ge q30) => have q36 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q32 q29 q33) q35 :);
     have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q36 q37) (Cash.Proof.hadd _ _ _ _ _ q28 q41 q43) q44 :); (Cash.Proof.hfalse q45 :) :); have q121 := (Cash.Proof.hadd _ _ _ _ _ q28 q120
     (@Cash.Proof.both _ _ q18 q19 _ _ _ _ _ (@Cash.Proof.ajs _ _ q18 _) (@Cash.Proof.right1 _ _ _ q24 q19 _ _ q42 (@Cash.Proof.azr _ _ _)) q91) :); have q123 := (fun (q47 : Cash.Proof.Holds Cash.Proof.Kind.gt q48) => have q70 := (fun
     (q67 : Cash.Proof.Holds Cash.Proof.Kind.eq q30) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q67 q47 q68) :); have q71 := (Or.resolve_right (Or.imp q62 q66 (And.right q31)) q70 :); have q92 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heqMul _ _ _ q71 q79) (Cash.Proof.mulL _ _ _ _ _ _ q82 q87 q91) :); have q100 := (Cash.Proof.heqMul _ _ _ q92 (Cash.Proof.mulL _ _ _ _ _ _ q94 q97 q99) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q100 q121
     (@Cash.Proof.both _ _ _ q98 _ _ _ _ _ (@Cash.Proof.both _ _ _ q25 _ q18 _ _ _ q113 q44 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) q116 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q122 :) :);
     (Or.elim (Cash.Proof.branchWeak _ _ q68) q46 q123 :)
   let q127 := max q2 0
   have q129 := fun (q126 : q127 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q19 _ q112 q16 (@Cash.Proof.left1 _ _ _ q98 q19 _ _ (@Cash.Proof.aj _ _ q98 q19) (@Cash.Proof.aj _ _ _ _))) q126
   have q131 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q9) q16 (@Cash.Proof.azl (Scale.R g) q9 q19)
   have q133 := fun (q130 : q127 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q131 q130
   have q135 := @Cash.Proof.azr (Scale.R g) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q136 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 t) q38 q135
   have q137 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q136 h
   have q138 := @Cash.Proof.cLeaf (Scale.R g) q9 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf (Scale.R g) q9 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf (Scale.R g) q9 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q138 q141 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5) (Cash.Proof.normNeg _ _ _ q58 q142) (@Cash.Proof.right0 _ _ _ _ q48 _ _ q74 q78)
   have q144 := And.left (@Cash.Rules.max_rule (Scale.R g) q9 q4 0)
   have q145 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q143 q144
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 rfl
   have q147 := Cash.Proof.mulR _ _ _ _ _ _ q12 q146 (@Cash.Proof.ajs _ _ q18 _)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
   have q149 := Cash.Proof.mulR _ _ _ _ _ _ q148 q105 (@Cash.Proof.ajs _ _ _ _)
   have q150 := Cash.Proof.hmul _ _ _ _ _ q137 q145 (Cash.Proof.mulR _ _ _ _ _ _ q147 q149 q91)
   have q156 := fun (q125 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q25 q24)) => have q151 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q150 q125 (@Cash.Proof.both _ _ _ _ q25 q24 _ _ _
     (@Cash.Proof.left1 _ _ _ q18 q25 _ _ q23 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ q24) (@Cash.Proof.aj _ _ _ _)) :); have q153 := (fun (q134 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
     (Cash.Proof.node q98 q19))) => have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q134 q151 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q113 (@Cash.Proof.both _ _ q98 q19 _ q24 _ _ _ q116 q42 (@Cash.Proof.azl
     (Scale.R g) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :) :); have q154 := (Or.resolve_left (Or.imp q129 q133 (And.right q40)) q153 :);
     have q155 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q154 (@Cash.Proof.hadd _ _ _ _ q18 _ q24 (@Cash.Proof.hmul _ _ _ _ _ q48 q18 q137 q32 q12) q125 (@Cash.Proof.right0 _ _ q25 q24 q18 _ q24 q23 (@Cash.Proof.azl _ _ q24))) q42 :);
     (Cash.Proof.hfalse q155 :)
   have q158 := fun (q1 : ¬q3 = q6) => Or.elim (Or.imp q21 q27 (Cash.Proof.neCases _ _ _ q1)) q124 q156
   exact Classical.byContradiction q158)

theorem tail_smul (a : g.R) {t : g.R} (h : 0 ≤ t) :
    (t • X).tail (t • Y) (t*a) = t * X.tail Y a := by
  have e : (t • X).shift (t*a) ⊔ t • Y = t • (X.shift a ⊔ Y) := by
    (suffices q0 : ∀ (x y : Scale.R g), max (max t 0 * x + t * a) (max t 0 * y) = max t 0 * max (x + a) y from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
        have q2 := Joint.rep_shift _ (t * a) (Joint.rep_smul _ t q1)
        have q3 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
        have q4 := Joint.rep_smul _ t (Joint.rep_sup _ (Joint.rep_shift _ a q1) q3)
        have q5 := Joint.rep_eq _ (Joint.rep_sup _ q2 (Joint.rep_smul _ t q3)) q4
        have q8 := fun (q6 : Scale.R g) (q7 : Scale.R g) => q0 q6 q7
        exact Iff.mpr q5 (@Joint.last _ A V X Y (joint X Y) _ q8)); intro _ _)
    rw [max_eq_left h]; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2
                         let q2 := t * qi1 + t * a
                         let q3 := max q2 (t * qi2)
                         let q4 := qi1 + a
                         let q5 := t * max q4 qi2
                         have q7 := @Scale.instIsStrictOrderedRingR g
                         let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                         let q9 := Cash.Proof.pre (max q4 qi2) 1 Cash.Proof.eps
                         have q10 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q9)
                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                         have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) (@Cash.Proof.normAtom (Scale.R g) q8 (max q4 qi2)) q11
                         let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
                         have q14 := @Cash.Proof.cLeaf (Scale.R g) q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q14
                         let q16 := Cash.Proof.pre t 1 q9
                         let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                         let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                         have q19 := Cash.Proof.normSub _ _ _ _ _ q12 q15 (@Cash.Proof.aj (Scale.R g) q8 q17 q18)
                         have q20 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => Cash.Proof.certify _ _ _ _ q19 q6
                         have q22 := @Cash.Proof.cLeaf (Scale.R g) q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                         let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                         have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q12 q22) (@Cash.Proof.ajs (Scale.R g) q8 q23 q24)
                         have q26 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q25 q21
                         have q28 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q29 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                         have q30 := @Cash.Proof.cLeaf (Scale.R g) q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q31 := Cash.Proof.pre a 1 Cash.Proof.eps
                         have q32 := @Cash.Proof.cLeaf (Scale.R g) q8 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q33 := Cash.Proof.both _ _ _ _ _ _ _ q30 q32 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                         have q34 := Cash.Proof.both _ _ _ _ _ _ _ q28 q33 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                         let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                         let q37 := Cash.Proof.node q36 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31))
                         have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 (max q4 qi2)) (@Cash.Proof.normNeg _ _ q4 _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1)
                           (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.aj _ _ _ _)) q33) (@Cash.Proof.aj _ _ _ _)
                         have q39 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q4 qi2)
                         have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q39
                         have q42 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q9)
                         have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                         have q44 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q29)
                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                         have q46 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q31)
                         have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
                         have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@Cash.Proof.ajs _ _ _ _)
                         have q49 := Cash.Proof.mulL _ _ _ _ _ _ q43 q48 (@Cash.Proof.aj _ _ q17 _)
                         have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q16) rfl
                         let q51 := Cash.Proof.pre t 1 q31
                         have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q51) rfl
                         let q53 := Cash.Proof.pre t 1 q29
                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q53) rfl
                         have q55 := Cash.Proof.mulL _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj _ _ _ _)
                         let q56 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
                         have q57 := Cash.Proof.mulL _ _ _ _ _ _ q50 q55 (@Cash.Proof.aj (Scale.R g) q8 q24 q56)
                         have q59 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q29)
                         have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                         have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q60
                         have q62 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q31)
                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                         have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) (@Cash.Proof.normAtom (Scale.R g) q8 a) q63
                         have q65 := Cash.Proof.normAdd _ _ _ _ _ q61 q64 (@Cash.Proof.ajs _ _ _ _)
                         have q66 := @Cash.Proof.cLeaf (Scale.R g) q8 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q67 := @Cash.Proof.cLeaf (Scale.R g) q8 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                         have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q65 q68) (@Cash.Proof.ajs _ _ q23 _)
                         have q70 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q2 (t * qi2))
                         have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 q70
                         have q78 := fun (q76 : max q4 qi2 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ q36 q37 (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1)
                           (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normNeg _ _ _ _ q36 (@Cash.Proof.normAtom (Scale.R g) q8 (max q4 qi2)) (@Cash.Proof.cLeaf _ _ q9 _ _ rfl))
                           (@Cash.Proof.ajs _ _ _ q36)) q76
                         let q80 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                         have q81 := @Cash.Proof.ajs (Scale.R g) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) q36
                         have q82 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 (max q4 qi2)) q82
                         have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q83 q81
                         have q86 := fun (q79 : max q4 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 q79
                         have q87 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q4 qi2)
                         have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q9) rfl
                         have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q80) rfl
                         have q94 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj _ _ _ _)
                         have q95 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q80)
                         have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                         have q97 := Cash.Proof.mulL _ _ _ _ _ _ q43 q96 (@Cash.Proof.ajs _ _ q17 _)
                         have q99 := @Cash.Proof.epsR (Scale.R g) q8 (Cash.Proof.pre t 1 q80)
                         have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                         have q101 := Cash.Proof.mulL _ _ _ _ _ _ q100 q50 (@Cash.Proof.aj _ _ _ q24)
                         have q102 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q80)
                         have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                         have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q103
                         have q105 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre t 1 q80) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q104 q105) (@Cash.Proof.ajs _ _ q23 _)
                         have q107 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q2 (t * qi2))
                         have q108 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (And.left q107)
                         have q112 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q17 q18)) => have q72 := (Cash.Proof.hadd _ _ _ _ _ q27 q71 (@Cash.Proof.left1 _ _ q17 q18 _ _ _ (@Cash.Proof.right1 _ _ _ q23 q18 _ _
                           (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ q17 _)) :); have q74 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => have q41 := (Cash.Proof.heq _ _ q40 q35
                           (@Cash.Proof.both _ _ _ _ q36 _ _ _ _ (@Cash.Proof.cLeaf _ _ q9 _ _ rfl) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q29 _ _ rfl) (@Cash.Proof.cLeaf _ _ q31 _ _ rfl) (@Cash.Proof.azl
                           (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); have q58 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q41 q49) q57 :);
                           have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q72 (@Cash.Proof.both _ _ q24 q56 q17 _ _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) q68 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :);
                           (Cash.Proof.hfalse q73 :) :); have q109 := (Cash.Proof.hadd _ _ _ _ _ q27 q108 (@Cash.Proof.both _ _ q17 q18 _ q23 _ _ _ (@Cash.Proof.ajs _ _ q17 _) (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) (@Cash.Proof.azr _ _ _)) :);
                           have q111 := (fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)))) => have q90 := (fun
                           (q88 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q37 _ _ q88 q75 q34) :); have q91 := (Or.resolve_left (Or.imp q78 q86 (And.right q87)) q90 :);
                           have q98 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q91 q94) q97 :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q98 q101) q109
                           (@Cash.Proof.both _ _ _ q24 _ q17 _ _ _ q105 (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q110 :) :);
                           (Or.elim (Cash.Proof.branchWeak _ _ q34) q74 q111 :)
                         let q115 := max q2 (t * qi2)
                         have q117 := fun (q114 : q115 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 q56 q18 _ q65 q15 (@Cash.Proof.aj _ _ q56 q18)) q114
                         have q120 := fun (q118 : q115 = t * qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q18 _ q104 q15 (@Cash.Proof.aj _ _ _ q18)) q118
                         have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                         have q123 := @Cash.Proof.azr (Scale.R g) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                         have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) q122 q123
                         have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 h
                         have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q59 rfl
                         have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                         have q128 := Cash.Proof.mulR _ _ _ _ _ _ q126 q127 (@Cash.Proof.ajs _ _ _ _)
                         have q129 := @Cash.Proof.aj (Scale.R g) q8 q17 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 0⟩ q53))
                         have q130 := Cash.Proof.hmul _ _ _ _ _ q125 q40 (Cash.Proof.mulR _ _ _ _ _ _ q11 q128 q129)
                         have q135 := @Cash.Proof.cLeaf (Scale.R g) q8 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q136 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q135
                         have q137 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 (max q4 qi2)) q136 (@Cash.Proof.aj _ _ _ _)
                         have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q137 (And.left q87)
                         have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 rfl
                         have q140 := Cash.Proof.mulR _ _ _ _ _ _ q11 q139 (@Cash.Proof.ajs _ _ q17 _)
                         have q143 := fun (q113 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q24 q23)) => have q131 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q130 q113 (@Cash.Proof.both _ _ q17 _ q24 q23 _ _ _ q22
                           (@Cash.Proof.aj _ _ _ q23) (@Cash.Proof.azl _ _ _)) :); have q133 := (fun (q121 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q56 q18)) =>
                           have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q121 q131 (@Cash.Proof.both _ _ q56 q18 _ q23 _ _ _ q68 (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :);
                           (Cash.Proof.hfalse q132 :) :); have q134 := (Or.resolve_left (Or.imp q117 q120 (And.right q107)) q133 :); have q141 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q125 q138 q140) q113
                           (@Cash.Proof.right0 _ _ q24 q23 _ _ _ (@Cash.Proof.left1 _ _ _ q17 q24 _ _ q22 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ q23)) :); have q142 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q134 q141
                           (@Cash.Proof.both _ _ _ q18 _ q23 _ _ _ q105 (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q142 :)
                         have q145 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q20 q26 (Cash.Proof.neCases _ _ _ q1)) q112 q143
                         exact Classical.byContradiction q145)
  rw [tail_eq,tail_eq,e,d_smul,max_eq_left h]

theorem owe_seg_var (a b : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).owe (Y.seg W t) ((1-t)*a+t*b) ≤ (1-t)*X.owe Y a + t*Z.owe W b := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← owe_smul X Y a (sub_nonneg.mpr k),← owe_smul _ _ _ h]
  exact owe_add ..

theorem owe_seg (a : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).owe (Y.seg W t) a ≤ (1-t)*X.owe Y a + t*Z.owe W a := by
  simpa only [show (1-t)*a+t*a=a by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := (1 - t) * a + t * a
                                     have q4 := @Scale.instIsStrictOrderedRingR g
                                     let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                     have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q6) rfl
                                     have q9 := Cash.Proof.mulL _ _ _ _ _ _ q7 q8 (@Cash.Proof.aj _ _ _ _)
                                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                                       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q5 a) q9
                                     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q6) rfl
                                     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) (@Cash.Proof.normAtom (Scale.R g) q5 a) q11
                                     have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre t 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q14 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                     have q15 := Cash.Proof.normAdd _ _ _ _ _ q10 q12 (Cash.Proof.left1 _ _ _ _ _ q13 q14)
                                     have q16 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) (Cash.Proof.normNeg _ _ _ q15 q16) q16
                                     have q18 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 a) => Cash.Proof.certify _ _ _ _ q17 q3
                                     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) q16
                                     have q22 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt a q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q20 q16) q19
                                     have q24 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q25 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q24
                                     have q27 := fun (q23 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q23 q25 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :);
                                       (Cash.Proof.hfalse q26 :)
                                     have q30 := fun (q1 : ¬q2 = a) => have q28 := (Or.resolve_left (Or.imp q18 q22 (Cash.Proof.neCases _ _ _ q1)) q27 :); have q29 := (Cash.Proof.hadd _ _ _ _ _ q28 (@Cash.Proof.hz (Scale.R g) q5)
                                       (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                                     exact Classical.byContradiction q30)] using owe_seg_var X Y Z W a a h k


theorem tail_seg_var (a b : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).tail (Y.seg W t) ((1-t)*a+t*b) ≤ (1-t)*X.tail Y a + t*Z.tail W b := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k,← tail_smul X Y a (sub_nonneg.mpr k),← tail_smul _ _ _ h]
  exact tail_add ..

theorem tail_seg (a : g.R) {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).tail (Y.seg W t) a ≤ (1-t)*X.tail Y a + t*Z.tail W a := by
  simpa only [show (1-t)*a+t*a=a by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := (1 - t) * a + t * a
                                     have q4 := @Scale.instIsStrictOrderedRingR g
                                     let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                     have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q6) rfl
                                     have q9 := Cash.Proof.mulL _ _ _ _ _ _ q7 q8 (@Cash.Proof.aj _ _ _ _)
                                     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                                       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q5 a) q9
                                     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q6) rfl
                                     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) (@Cash.Proof.normAtom (Scale.R g) q5 a) q11
                                     have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre t 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q14 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                     have q15 := Cash.Proof.normAdd _ _ _ _ _ q10 q12 (Cash.Proof.left1 _ _ _ _ _ q13 q14)
                                     have q16 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) (Cash.Proof.normNeg _ _ _ q15 q16) q16
                                     have q18 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 a) => Cash.Proof.certify _ _ _ _ q17 q3
                                     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) q16
                                     have q22 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt a q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q20 q16) q19
                                     have q24 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                     have q25 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q24
                                     have q27 := fun (q23 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q23 q25 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :);
                                       (Cash.Proof.hfalse q26 :)
                                     have q30 := fun (q1 : ¬q2 = a) => have q28 := (Or.resolve_left (Or.imp q18 q22 (Cash.Proof.neCases _ _ _ q1)) q27 :); have q29 := (Cash.Proof.hadd _ _ _ _ _ q28 (@Cash.Proof.hz (Scale.R g) q5)
                                       (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                                     exact Classical.byContradiction q30)] using tail_seg_var X Y Z W a a h k

theorem owe_sort (a : g.R) :
    (X ⊓ Y).owe (Z ⊓ W) a + (X ⊔ Y).owe (Z ⊔ W) a ≤ X.owe Z a + Y.owe W a := by
  have h₁ := (X ⊓ Y).owe_bound (Z ⊓ W) ((X.shift a ⊔ Z) ⊓ (Y.shift a ⊔ W)) (a := a)
    (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
      ((shift_mono inf_le_right le_rfl).trans le_sup_left))
    (inf_le_inf le_sup_right le_sup_right)
  have h₂ := (X ⊔ Y).owe_bound (Z ⊔ W) ((X.shift a ⊔ Z) ⊔ (Y.shift a ⊔ W)) (a := a)
    (by rw [show (X ⊔ Y).shift a = X.shift a ⊔ Y.shift a by (suffices q0 : ∀ (x y : Scale.R g), max x y + a = max (x + a) (y + a) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                have q3 := Joint.rep_sup _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ a q2)
                                                                have q4 := Joint.rep_eq _ (Joint.rep_shift _ a (Joint.rep_sup _ q1 q2)) q3
                                                                have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                exact Iff.mpr q4 (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2
                                                                       let q2 := max (qi1 + a) (qi2 + a)
                                                                       have q4 := @Scale.instIsStrictOrderedRingR g
                                                                       let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                       have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q7 := Cash.Proof.pre (max qi1 qi2) 1 Cash.Proof.eps
                                                                       have q8 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q9 := Cash.Proof.both _ _ _ _ _ _ _ q6 q8 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.ajs _ _ _ _)) q9
                                                                       let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                       let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                       have q13 := @Cash.Proof.aj (Scale.R g) q5 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                       let q14 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                       let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                       have q16 := Cash.Proof.right0 _ _ _ _ _ q13 (@Cash.Proof.aj (Scale.R g) q5 q14 q15)
                                                                       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q10 q16
                                                                       have q18 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (max qi1 qi2 + a) q2) => Cash.Proof.certify _ _ _ _ q17 q3
                                                                       have q20 := @Cash.Proof.normAtom (Scale.R g) q5 (max qi1 qi2)
                                                                       let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                       let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                       have q23 := Cash.Proof.normAdd _ _ _ _ _ q20 (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs (Scale.R g) q5 q21 q22)
                                                                       have q24 := @Cash.Proof.cLeaf (Scale.R g) q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                       have q26 := @Cash.Proof.normNeg (Scale.R g) _ q2 q12 q25 (@Cash.Proof.normAtom (Scale.R g) q5 q2) q24
                                                                       let q27 := Cash.Proof.node q25 q22
                                                                       have q28 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj (Scale.R g) q5 q27 q21)
                                                                       have q30 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (max qi1 qi2 + a)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q26 q28) q19
                                                                       have q34 := fun (q32 : max (qi1 + a) (qi2 + a) = qi1 + a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ q25 _
                                                                         (@Cash.Proof.normAdd _ _ qi1 a _ q22 _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) q26
                                                                         (@Cash.Proof.left0 _ _ q22 _ q25 q27 _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj _ _ q27 _))) q32
                                                                       have q37 := fun (q35 : max (qi1 + a) (qi2 + a) = qi2 + a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ q25 _
                                                                         (@Cash.Proof.normAdd _ _ qi2 a _ q22 _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) q26
                                                                         (@Cash.Proof.left0 _ _ q22 _ q25 q27 _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj _ _ q27 _))) q35
                                                                       have q38 := @Cash.Rules.max_rule (Scale.R g) q5 (qi1 + a) (qi2 + a)
                                                                       let q40 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                       have q41 := And.left (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                       have q42 := @Cash.Proof.cLeaf (Scale.R g) q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q42
                                                                       have q44 := @Cash.Proof.ajs (Scale.R g) q5 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                                                       have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q43 q44) q41
                                                                       have q47 := @Cash.Proof.cLeaf (Scale.R g) q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q48 := Cash.Proof.both _ _ _ _ _ _ _ q47 q8 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q52 := And.right (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                       have q53 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q53
                                                                       have q55 := @Cash.Proof.ajs (Scale.R g) q5 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                       have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q54 q55) (And.left q52)
                                                                       have q58 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q8 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q63 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q14 q15)) => have q50 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27
                                                                         (Cash.Proof.leaf ⟨1, 0, 0⟩ q40))) => have q46 := (Cash.Proof.hadd _ _ _ _ _ q31 q39 (@Cash.Proof.both _ _ q14 q15 q27 _ _ _ _
                                                                         (@Cash.Proof.both _ _ q12 _ q25 q22 _ _ _ q24 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.ajs _ _ q15 _)
                                                                         (@Cash.Proof.azl _ _ _)) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q46 q48 :); (Cash.Proof.hfalse q49 :) :); have q61 := (fun
                                                                         (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)))) =>
                                                                         have q57 := (Cash.Proof.hadd _ _ _ _ _ q31 q51 (@Cash.Proof.both _ _ q14 q15 q27 _ _ _ _ (@Cash.Proof.both _ _ q12 _ q25 q22 _ _ _ q24
                                                                         (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.ajs _ _ q15 _) (@Cash.Proof.azl _ _ _)) :);
                                                                         have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q57 q59 :); (Cash.Proof.hfalse q60 :) :); (Or.elim (Or.imp q34 q37 (And.right (And.right q38))) q50 q61 :)
                                                                       have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 a _ q22 _
                                                                         (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) (@Cash.Proof.both _ _ q22 _ _ _ _ _ _ q6 q53
                                                                         (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ q12 q14 _ q13 (@Cash.Proof.aj _ _ q14 _))
                                                                       have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (And.left (And.right q38))
                                                                       have q69 := fun (q67 : max qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 _ _ q15 _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1)
                                                                         (@Cash.Proof.normNeg _ _ _ q21 q15 q20 q8) (@Cash.Proof.aj _ _ _ q15)) q67
                                                                       have q72 := fun (q70 : max qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 _ _ q15 _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2)
                                                                         (@Cash.Proof.normNeg _ _ _ q21 q15 q20 q8) (@Cash.Proof.aj _ _ _ q15)) q70
                                                                       have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ q22 _
                                                                         (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) (@Cash.Proof.both _ _ q22 _ _ _ _ _ _ q6 q42
                                                                         (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ q12 q14 _ q13 (@Cash.Proof.aj _ _ q14 _))
                                                                       have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.left q38)
                                                                       have q77 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q78 := Cash.Proof.both _ _ _ _ _ _ _ q42 q77 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q83 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q84 := Cash.Proof.both _ _ _ _ _ _ _ q24 q83 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q85 := Cash.Proof.both _ _ _ _ _ _ _ q84 q58 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                       have q87 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 q21)) => have q76 := (Cash.Proof.hadd _ _ _ _ _ q64 q75
                                                                         (@Cash.Proof.both _ _ q27 q21 q14 _ _ _ _ (@Cash.Proof.both _ _ q25 q22 q12 _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) q6 (@Cash.Proof.azl
                                                                         (Scale.R g) q5 Cash.Proof.z)) q44 (@Cash.Proof.azl _ _ _)) :); have q80 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf
                                                                         ⟨1, 0, 0⟩ q40) q15)) => have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q73 q76 q78 :); (Cash.Proof.hfalse q79 :) :); have q81 := (Or.resolve_left
                                                                         (Or.imp q69 q72 (And.right q52)) q80 :); have q82 := (Cash.Proof.hadd _ _ _ _ _ q64 q81 (@Cash.Proof.left1 _ _ q27 q21 _ _ _ (@Cash.Proof.right1 _ _ _ q15 q21 _ _ q8
                                                                         (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ q27 _)) :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q82 q85 :); (Cash.Proof.hfalse q86 :)
                                                                       have q89 := fun (q1 : ¬max qi1 qi2 + a = q2) => Or.elim (Or.imp q18 q30 (Cash.Proof.neCases _ _ _ q1)) q63 q87
                                                                       exact Classical.byContradiction q89)]
        exact sup_le_sup le_sup_left le_sup_left)
    (sup_le_sup le_sup_right le_sup_right)
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by
      rw [owe_eq,owe_eq]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := shift X a ⊔ Z
       let q3 := shift Y a ⊔ W
       let q4 := tr (q2 ⊓ q3)
       let q5 := tr (q2 ⊔ q3)
       let q6 := q4 - tr (Z ⊓ W) + (q5 - tr (Z ⊔ W))
       let q7 := tr q2 - tr Z + (tr q3 - tr W)
       have q9 := @Scale.instIsStrictOrderedRingR g
       let q10 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
       let q11 := Cash.Proof.pre (tr Z) 1 Cash.Proof.eps
       have q12 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr Z)) q12
       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr q2)) q13 (@Cash.Proof.ajs _ _ _ _)
       let q15 := Cash.Proof.pre (tr W) 1 Cash.Proof.eps
       have q16 := @Cash.Proof.cLeaf (Scale.R g) q10 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr W)) q16
       have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr q3)) q17 (@Cash.Proof.ajs _ _ _ _)
       let q19 := Cash.Proof.pre (tr q2) 1 Cash.Proof.eps
       let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
       let q21 := Cash.Proof.pre (tr q3) 1 Cash.Proof.eps
       let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
       let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
       let q24 := Cash.Proof.node q22 q20
       have q25 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q20 q22) (@Cash.Proof.aj (Scale.R g) q10 q23 q24)
       let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
       have q27 := @Cash.Proof.aj (Scale.R g) q10 q26 (Cash.Proof.node q23 q24)
       have q28 := @Cash.Proof.normAdd _ q10 _ _ _ _ _ q14 q18 (Cash.Proof.left1 _ _ _ _ _ q25 q27)
       have q29 := @Cash.Proof.normAtom (Scale.R g) q10 (tr (Z ⊓ W))
       let q30 := Cash.Proof.pre (tr (Z ⊓ W)) 1 Cash.Proof.eps
       have q31 := @Cash.Proof.cLeaf (Scale.R g) q10 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q32 := Cash.Proof.pre q4 1 Cash.Proof.eps
       let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
       let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
       have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q4) (Cash.Proof.normNeg _ _ _ q29 q31) (@Cash.Proof.ajs (Scale.R g) q10 q33 q34)
       have q36 := @Cash.Proof.normAtom (Scale.R g) q10 (tr (Z ⊔ W))
       let q37 := Cash.Proof.pre (tr (Z ⊔ W)) 1 Cash.Proof.eps
       have q38 := @Cash.Proof.cLeaf (Scale.R g) q10 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q39 := Cash.Proof.pre q5 1 Cash.Proof.eps
       let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
       let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
       have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) (Cash.Proof.normNeg _ _ _ q36 q38) (@Cash.Proof.aj (Scale.R g) q10 q40 q41)
       have q43 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q40 q34) (Cash.Proof.node q33 q41)
       have q44 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q34 q40) (@Cash.Proof.aj (Scale.R g) q10 q33 q41) q43
       have q45 := @Cash.Proof.cLeaf (Scale.R g) q10 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q46 := @Cash.Proof.cLeaf (Scale.R g) q10 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q48 := @Cash.Proof.cLeaf (Scale.R g) q10 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q49 := @Cash.Proof.cLeaf (Scale.R g) q10 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q51 := Cash.Proof.both _ _ _ _ _ _ _ q47 q50 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q52 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q35 q42 q44) q51
       let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
       let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
       let q55 := Cash.Proof.node q53 q20
       have q56 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q20 q53) (@Cash.Proof.aj (Scale.R g) q10 q54 q55)
       let q57 := Cash.Proof.node q54 q55
       have q58 := Cash.Proof.left1 _ _ _ _ _ q56 (@Cash.Proof.aj (Scale.R g) q10 q22 q57)
       let q59 := Cash.Proof.node q22 q57
       have q60 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.aj (Scale.R g) q10 q23 q59)
       have q61 := @Cash.Proof.aj (Scale.R g) q10 q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
       let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
       let q63 := Cash.Proof.node q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
       have q64 := Cash.Proof.right1 _ _ _ _ _ q61 (@Cash.Proof.aj (Scale.R g) q10 q62 q63)
       let q65 := Cash.Proof.node q62 q63
       let q66 := Cash.Proof.node q23 q59
       have q67 := Cash.Proof.both _ _ _ _ _ _ _ q64 q60 (@Cash.Proof.aj (Scale.R g) q10 q65 q66)
       have q69 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q52 q67) q8
       have q71 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q72 := @Cash.Proof.cLeaf (Scale.R g) q10 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q73 := @Cash.Proof.cLeaf (Scale.R g) q10 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q74 := @Cash.Proof.cLeaf (Scale.R g) q10 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q76 := Cash.Proof.both _ _ _ _ _ _ _ q72 q75 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q77 := Cash.Proof.both _ _ _ _ _ _ _ q71 q76 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
       let q79 := Cash.Proof.node q41 q78
       have q80 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q41 q78) (@Cash.Proof.aj (Scale.R g) q10 q33 q79)
       let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
       let q82 := Cash.Proof.node q33 q79
       have q83 := Cash.Proof.right1 _ _ _ _ _ q80 (@Cash.Proof.aj (Scale.R g) q10 q81 q82)
       let q84 := Cash.Proof.node q81 q82
       have q85 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q84
       have q86 := @Cash.Proof.ajs (Scale.R g) q10 q34 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
       let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q34
       have q88 := Cash.Proof.left1 _ _ _ _ _ q86 (@Cash.Proof.aj (Scale.R g) q10 q40 q87)
       let q89 := Cash.Proof.node q40 q87
       let q90 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q84
       have q91 := Cash.Proof.both _ _ _ _ _ _ _ q88 (Cash.Proof.right1 _ _ _ _ _ q83 q85) (@Cash.Proof.aj (Scale.R g) q10 q89 q90)
       have q92 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q35 q42 q44) (Cash.Proof.normNeg _ _ _ q28 q77) q91
       have q93 := fun (q70 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ q92 q70
       have q95 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr q2)) (@Cash.Proof.normAtom (Scale.R g) q10 (tr q3)) (@Cash.Proof.ajs (Scale.R g) q10 q20 q22)
       have q96 := Cash.Proof.normSub _ _ _ _ _ q95 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ q4 q5 q33 q40 _ (@Cash.Proof.normAtom (Scale.R g) q10 q4) (@Cash.Proof.normAtom (Scale.R g) q10 q5) (@Cash.Proof.ajs _ _ q33 q40))
         (@Cash.Proof.both _ _ q40 q33 q62 q54 _ _ _ q45 q48 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z))) (@Cash.Proof.right1 _ _ q62 q54 q24 _ _ (@Cash.Proof.left1 _ _ q22 q20 q54 _ _ (@Cash.Proof.ajs _ _ q20 q54)
         (@Cash.Proof.aj _ _ q22 _)) (@Cash.Proof.aj _ _ q62 _))
       have q97 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q96 (@tr_inf_add_tr_sup g A V q2 q3)
       have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
       have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q21) rfl
       have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q32) rfl
       have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q19) rfl
       have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj (Scale.R g) q10 q33 q78)
       let q103 := Cash.Proof.node q33 q78
       have q104 := Cash.Proof.mulL _ _ _ _ _ _ q99 q102 (@Cash.Proof.aj (Scale.R g) q10 q81 q103)
       have q105 := Cash.Proof.mulL _ _ _ _ _ _ q98 q104 (@Cash.Proof.aj _ _ q40 _)
       have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 (tr Z)) (@Cash.Proof.normAtom (Scale.R g) q10 (tr W)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normNeg _ _ _ _ _
         (@Cash.Proof.normAdd _ _ _ _ _ q53 _ q29 q36 (@Cash.Proof.aj _ _ _ q53)) (@Cash.Proof.both _ _ _ q53 q34 q41 _ _ _ q31 q38 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z))) (@Cash.Proof.both _ _ _ _ q34 q41 q87 _ _
         (@Cash.Proof.aj _ _ _ q34) (@Cash.Proof.aj _ _ _ q41) (@Cash.Proof.aj _ _ q87 _))
       have q107 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q106 (@tr_inf_add_tr_sup g A V Z W)
       have q108 := Cash.Proof.both _ _ _ _ _ _ _ q71 q31 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q109 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.azr (Scale.R g) q10 q62)
       have q110 := @Cash.Proof.left0 (Scale.R g) _ q53 q20 q41 Cash.Proof.z q20 q38 (@Cash.Proof.azl (Scale.R g) q10 q20)
       let q111 := Cash.Proof.node q54 q20
       have q112 := @Cash.Proof.left1 (Scale.R g) _ q54 q55 q41 q20 q111 q110 (@Cash.Proof.aj (Scale.R g) q10 q54 q20)
       have q113 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.aj (Scale.R g) q10 q22 q111)
       have q114 := Cash.Proof.both _ _ _ _ _ _ _ q72 q113 (@Cash.Proof.azl _ _ _)
       have q115 := @Cash.Proof.aj (Scale.R g) q10 q62 (Cash.Proof.node q22 q111)
       have q117 := @Cash.Proof.cLeaf (Scale.R g) q10 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q118 := @Cash.Proof.cLeaf (Scale.R g) q10 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q119 := Cash.Proof.both _ _ _ _ _ _ _ q48 q118 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q120 := @Cash.Proof.both (Scale.R g) _ q81 q103 q22 q111 Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q119 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q121 := @Cash.Proof.both (Scale.R g) _ q40 (Cash.Proof.node q81 q103) q62 (Cash.Proof.node q22 q111) Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q120 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q123 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q65 q66)) => have q116 := (Cash.Proof.hadd _ _ _ _ _ q94 q107 (Cash.Proof.both _ _ _ _ _ _ _ q109 q114 q115) :);
         have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q97 q105) q116 q121 :); (Cash.Proof.hfalse q122 :)
       have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
       have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q30) rfl
       have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q15) rfl
       have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q37) rfl
       have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj (Scale.R g) q10 q23 q53)
       have q130 := @Cash.Proof.aj (Scale.R g) q10 q63 (Cash.Proof.node q23 q53)
       have q131 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q61) q129 q130
       have q132 := Cash.Proof.both _ _ _ _ _ _ _ q12 q46 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q133 := Cash.Proof.left1 _ _ _ _ _ q132 (@Cash.Proof.azr (Scale.R g) q10 q40)
       have q134 := Cash.Proof.left0 _ _ _ _ _ q49 (@Cash.Proof.azl (Scale.R g) q10 q78)
       have q135 := Cash.Proof.left1 _ _ _ _ _ q134 (@Cash.Proof.aj (Scale.R g) q10 q33 q78)
       have q136 := Cash.Proof.left1 _ _ _ _ _ q135 (@Cash.Proof.aj (Scale.R g) q10 q81 q103)
       have q137 := Cash.Proof.both _ _ _ _ _ _ _ q16 q136 (@Cash.Proof.azl _ _ _)
       have q138 := @Cash.Proof.aj (Scale.R g) q10 q40 (Cash.Proof.node q81 q103)
       have q140 := @Cash.Proof.cLeaf (Scale.R g) q10 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q141 := @Cash.Proof.cLeaf (Scale.R g) q10 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q74 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q143 := @Cash.Proof.both (Scale.R g) _ q22 q111 q81 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q73 q142 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q144 := @Cash.Proof.both (Scale.R g) _ q62 (Cash.Proof.node q22 q111) q40 (Cash.Proof.node q81 q103) Cash.Proof.z Cash.Proof.z Cash.Proof.z q140 q143 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
       have q146 := fun (q124 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q89 q90)) => have q139 := (Cash.Proof.hadd _ _ _ _ _ q124 (Cash.Proof.heqMul _ _ _ q107 q131) (Cash.Proof.both _ _ _ _ _ _ _ q133 q137 q138) :);
         have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q97 q139 q144 :); (Cash.Proof.hfalse q145 :)
       have q148 := fun (q1 : ¬q6 = q7) => Or.elim (Or.imp q69 q93 (Cash.Proof.neCases _ _ _ q1)) q123 q146
       exact Classical.byContradiction q148)

theorem tail_sort (a : g.R) :
    (X ⊓ Y).tail (Z ⊓ W) a ^ 2 + (X ⊔ Y).tail (Z ⊔ W) a ^ 2 ≤
      X.tail Z a ^ 2 + Y.tail W a ^ 2 := by
  refine le_trans ?_ ((X.shift a ⊔ Z).d_sort (Y.shift a ⊔ W) Z W)
  exact add_le_add
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (le_inf ((shift_mono inf_le_left le_rfl).trans le_sup_left)
        ((shift_mono inf_le_right le_rfl).trans le_sup_left))
      (inf_le_inf le_sup_right le_sup_right)) _)
    (pow_le_pow_left₀ (tail_nonneg ..) (tail_bound _ _ _
      (by rw [show (X ⊔ Y).shift a = X.shift a ⊔ Y.shift a by (suffices q0 : ∀ (x y : Scale.R g), max x y + a = max (x + a) (y + a) from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                  have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                  have q3 := Joint.rep_sup _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ a q2)
                                                                  have q4 := Joint.rep_eq _ (Joint.rep_shift _ a (Joint.rep_sup _ q1 q2)) q3
                                                                  have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                  exact Iff.mpr q4 (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 qi2
                                                                         let q2 := max (qi1 + a) (qi2 + a)
                                                                         have q4 := @Scale.instIsStrictOrderedRingR g
                                                                         let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                         have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         let q7 := Cash.Proof.pre (max qi1 qi2) 1 Cash.Proof.eps
                                                                         have q8 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q9 := Cash.Proof.both _ _ _ _ _ _ _ q6 q8 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.ajs _ _ _ _)) q9
                                                                         let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                         let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                         have q13 := @Cash.Proof.aj (Scale.R g) q5 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                         let q14 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                         let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                         have q16 := Cash.Proof.right0 _ _ _ _ _ q13 (@Cash.Proof.aj (Scale.R g) q5 q14 q15)
                                                                         have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q10 q16
                                                                         have q18 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (max qi1 qi2 + a) q2) => Cash.Proof.certify _ _ _ _ q17 q3
                                                                         have q20 := @Cash.Proof.normAtom (Scale.R g) q5 (max qi1 qi2)
                                                                         let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                         let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                         have q23 := Cash.Proof.normAdd _ _ _ _ _ q20 (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs (Scale.R g) q5 q21 q22)
                                                                         have q24 := @Cash.Proof.cLeaf (Scale.R g) q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                         have q26 := @Cash.Proof.normNeg (Scale.R g) _ q2 q12 q25 (@Cash.Proof.normAtom (Scale.R g) q5 q2) q24
                                                                         let q27 := Cash.Proof.node q25 q22
                                                                         have q28 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj (Scale.R g) q5 q27 q21)
                                                                         have q30 := fun (q19 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (max qi1 qi2 + a)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q26 q28) q19
                                                                         have q34 := fun (q32 : max (qi1 + a) (qi2 + a) = qi1 + a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ q25 _
                                                                           (@Cash.Proof.normAdd _ _ qi1 a _ q22 _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) q26
                                                                           (@Cash.Proof.left0 _ _ q22 _ q25 q27 _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj _ _ q27 _))) q32
                                                                         have q37 := fun (q35 : max (qi1 + a) (qi2 + a) = qi2 + a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ q25 _
                                                                           (@Cash.Proof.normAdd _ _ qi2 a _ q22 _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) q26
                                                                           (@Cash.Proof.left0 _ _ q22 _ q25 q27 _ (@Cash.Proof.ajs (Scale.R g) q5 q22 q25) (@Cash.Proof.aj _ _ q27 _))) q35
                                                                         have q38 := @Cash.Rules.max_rule (Scale.R g) q5 (qi1 + a) (qi2 + a)
                                                                         let q40 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                         have q41 := And.left (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                         have q42 := @Cash.Proof.cLeaf (Scale.R g) q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q42
                                                                         have q44 := @Cash.Proof.aj (Scale.R g) q5 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                                                         have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q43 q44) q41
                                                                         have q47 := @Cash.Proof.cLeaf (Scale.R g) q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q48 := Cash.Proof.both _ _ _ _ _ _ _ q8 q47 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q52 := And.right (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                         have q53 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q53
                                                                         have q55 := @Cash.Proof.aj (Scale.R g) q5 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                         have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q54 q55) (And.left q52)
                                                                         have q58 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q59 := Cash.Proof.both _ _ _ _ _ _ _ q8 q58 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q63 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q14 q15)) => have q50 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                           (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40))) => have q46 := (Cash.Proof.hadd _ _ _ _ _ q31 q39 (@Cash.Proof.both _ _ q14 q15 q27 _ _ _ _
                                                                           (@Cash.Proof.both _ _ q12 _ q25 q22 _ _ _ q24 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.aj _ _ q15 _)
                                                                           (@Cash.Proof.azl _ _ _)) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q46 q48 :); (Cash.Proof.hfalse q49 :) :); have q61 := (fun
                                                                           (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)))) =>
                                                                           have q57 := (Cash.Proof.hadd _ _ _ _ _ q31 q51 (@Cash.Proof.both _ _ q14 q15 q27 _ _ _ _ (@Cash.Proof.both _ _ q12 _ q25 q22 _ _ _ q24
                                                                           (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.aj _ _ q15 _) (@Cash.Proof.azl _ _ _)) :);
                                                                           have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q56 q57 q59 :); (Cash.Proof.hfalse q60 :) :);
                                                                           (Or.elim (Or.imp q34 q37 (And.right (And.right q38))) q50 q61 :)
                                                                         have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 a _ q22 _
                                                                           (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) (@Cash.Proof.both _ _ q22 _ _ _ _ _ _ q6 q53
                                                                           (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ q12 q14 _ q13 (@Cash.Proof.aj _ _ q14 _))
                                                                         have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (And.left (And.right q38))
                                                                         have q69 := fun (q67 : max qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 _ _ q15 _ (@Cash.Proof.normAtom
                                                                           (Scale.R g) q5 qi1) (@Cash.Proof.normNeg _ _ _ q21 q15 q20 q8) (@Cash.Proof.ajs _ _ _ q15)) q67
                                                                         have q72 := fun (q70 : max qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 _ _ q15 _ (@Cash.Proof.normAtom
                                                                           (Scale.R g) q5 qi2) (@Cash.Proof.normNeg _ _ _ q21 q15 q20 q8) (@Cash.Proof.ajs _ _ _ q15)) q70
                                                                         have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ q22 _
                                                                           (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ q22)) (@Cash.Proof.both _ _ q22 _ _ _ _ _ _ q6 q42
                                                                           (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ q12 q14 _ q13 (@Cash.Proof.aj _ _ q14 _))
                                                                         have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.left q38)
                                                                         have q77 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q78 := Cash.Proof.both _ _ _ _ _ _ _ q77 q42 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q83 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q84 := Cash.Proof.both _ _ _ _ _ _ _ q24 q83 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q85 := Cash.Proof.both _ _ _ _ _ _ _ q84 q58 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                         have q87 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 q21)) => have q76 := (Cash.Proof.hadd _ _ _ _ _ q64 q75
                                                                           (@Cash.Proof.both _ _ q27 q21 q14 _ _ _ _ (@Cash.Proof.both _ _ q25 q22 q12 _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) q6 (@Cash.Proof.azl
                                                                           (Scale.R g) q5 Cash.Proof.z)) q44 (@Cash.Proof.azl _ _ _)) :); have q80 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15 (Cash.Proof.leaf
                                                                           ⟨1, 0, 0⟩ q40))) => have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q73 q76 q78 :); (Cash.Proof.hfalse q79 :) :); have q81 := (Or.resolve_left
                                                                           (Or.imp q69 q72 (And.right q52)) q80 :); have q82 := (Cash.Proof.hadd _ _ _ _ _ q64 q81 (@Cash.Proof.left1 _ _ q27 q21 _ _ _ (@Cash.Proof.right0 _ _ q15 _ q21 _ _ q8
                                                                           (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q27 _)) :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q82 q85 :); (Cash.Proof.hfalse q86 :)
                                                                         have q89 := fun (q1 : ¬max qi1 qi2 + a = q2) => Or.elim (Or.imp q18 q30 (Cash.Proof.neCases _ _ _ q1)) q63 q87
                                                                         exact Classical.byContradiction q89)]
          exact sup_le_sup le_sup_left le_sup_left)
      (sup_le_sup le_sup_right le_sup_right)) _)

theorem owe_antitone (h : Y ≤ Z) (a : g.R) : X.owe Z a ≤ X.owe Y a := by
  rw [owe_eq,owe_eq]
  have u : X.shift a ⊔ Z ≤ (X.shift a ⊔ Y) ⊔ Z := sup_le_sup le_sup_left le_rfl
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := shift X a ⊔ Y
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.normAtom (Scale.R g) q4 (tr (q2 ⊔ Z))
   have q6 := @Cash.Proof.normAtom (Scale.R g) q4 (tr (shift X a ⊔ Z))
   let q7 := Cash.Proof.pre (tr (shift X a ⊔ Z)) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q9 := Cash.Proof.pre (tr (q2 ⊔ Z)) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q11 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q6 q8) q10
   have q12 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q11 (tr_mono u)
   let q13 := Cash.Proof.pre (tr Y) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (tr Y)) q14
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (tr q2)) q15 (@Cash.Proof.ajs _ _ _ _)
   have q17 := @Cash.Proof.cLeaf (Scale.R g) q4 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q18 := Cash.Proof.pre (tr q2) 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf (Scale.R g) q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.both _ _ _ _ _ _ _ q17 q19 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q21 := Cash.Proof.pre (tr Z) 1 Cash.Proof.eps
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (tr Z)) q22
   have q24 := Cash.Proof.normSub _ _ _ _ _ q6 q23 (@Cash.Proof.aj _ _ _ _)
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   let q29 := Cash.Proof.node q25 q26
   let q30 := Cash.Proof.node q28 q27
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q25 q26) (@Cash.Proof.ajs (Scale.R g) q4 q27 q28) (@Cash.Proof.aj (Scale.R g) q4 q29 q30)
   have q32 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q16 q20) q31
   have q34 := @le_sup_right (A.Pt V) ((A.lattice V).toSemilatticeSup) (shift X a) Y
   have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q15 (@Cash.Proof.aj _ _ _ _)) (tr_mono (le_inf q34 h))
   have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (tr q2)) (@Cash.Proof.normAtom (Scale.R g) q4 (tr Z)) (@Cash.Proof.aj _ _ _ _)
   have q37 := @Cash.Proof.normAtom (Scale.R g) q4 (tr (q2 ⊓ Z))
   have q38 := Cash.Proof.normAdd _ _ _ _ _ q37 q5 (@Cash.Proof.aj _ _ _ _)
   have q39 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q40 := Cash.Proof.pre (tr (q2 ⊓ Z)) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf (Scale.R g) q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q39 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q46 := Cash.Proof.node q43 q44
   have q47 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q43 q44) (@Cash.Proof.aj (Scale.R g) q4 q45 q46)
   let q48 := Cash.Proof.node q45 q46
   have q49 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q48
   have q50 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q38 q42) (Cash.Proof.right1 _ _ _ _ _ q47 q49)
   have q51 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 (@tr_inf_add_tr_sup g A V q2 Z)
   have q52 := Cash.Proof.hadd _ _ _ _ _ q35 q51 (@Cash.Proof.right0 _ _ _ q48 _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ q41 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ q48))
   have q53 := @Cash.Proof.left1 (Scale.R g) _ q25 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) Cash.Proof.z q25 q14 (@Cash.Proof.azr (Scale.R g) q4 q25)
   have q54 := @Cash.Proof.cLeaf (Scale.R g) q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf (Scale.R g) q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := @Cash.Proof.right0 (Scale.R g) _ q43 q44 q27 Cash.Proof.z q44 q55 (@Cash.Proof.azl (Scale.R g) q4 q44)
   have q57 := @Cash.Proof.both (Scale.R g) _ q28 q27 q45 q46 Cash.Proof.z q44 q44 q54 q56 (@Cash.Proof.azl (Scale.R g) q4 q44)
   have q58 := @Cash.Proof.both (Scale.R g) _ q29 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q48 q25 q44 (Cash.Proof.node q25 q44) q53 q57 (@Cash.Proof.aj (Scale.R g) q4 q25 q44)
   have q61 := fun (q1 : ¬tr (shift X a ⊔ Z) - tr Z ≤ tr q2 - tr Y) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 q52 q58 :);
     have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q59 (@Cash.Proof.both _ _ _ _ q25 q44 _ _ _ (@Cash.Proof.cLeaf _ _ q7 _ _ rfl) q39 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
   exact Classical.byContradiction q61)

theorem tail_antitone (h : Y ≤ Z) (a : g.R) : X.tail Z a ≤ X.tail Y a := by
  have d := (X.shift a ⊔ Y).d_sup Y Z
  rw [sup_eq_right.mpr h] at d
  exact le_trans (tail_bound _ _ _ (le_sup_left.trans le_sup_left) le_sup_right) d

theorem tail_shift (a b : g.R) : (X.shift b).tail Y a = X.tail Y (a+b) := by
  rw [add_comm,tail_eq,shift_shift,tail_eq]

@[simp] theorem tail_shift_shift (a b : g.R) :
    (X.shift b).tail (Y.shift b) a = X.tail Y a := by
  have e : (X.shift b).shift a ⊔ Y.shift b = (X.shift a ⊔ Y).shift b := by (suffices q0 : ∀ (x y : Scale.R g), max (x + b + a) (y + b) = max (x + a) y + b from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                               have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                               have q3 := Joint.rep_sup _ (Joint.rep_shift _ a (Joint.rep_shift _ b q1)) (Joint.rep_shift _ b q2)
                                                                               have q4 := Joint.rep_shift _ b (Joint.rep_sup _ (Joint.rep_shift _ a q1) q2)
                                                                               have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                               exact Iff.mpr (Joint.rep_eq _ q3 q4) (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
                                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                                      rename_i qi1 qi2
                                                                                      let q2 := qi1 + b + a
                                                                                      let q3 := max q2 (qi2 + b)
                                                                                      let q4 := qi1 + a
                                                                                      let q5 := max q4 qi2
                                                                                      let q6 := q5 + b
                                                                                      have q8 := @Scale.instIsStrictOrderedRingR g
                                                                                      let q9 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
                                                                                      have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5) (@Cash.Proof.normAtom (Scale.R g) q9 b) (@Cash.Proof.ajs _ _ _ _)
                                                                                      let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                      have q12 := @Cash.Proof.cLeaf (Scale.R g) q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) q12
                                                                                      let q14 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                                                      let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                                      let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                                      let q17 := Cash.Proof.node q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                                                                                      let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                                      have q19 := Cash.Proof.normSub _ _ _ _ _ q10 q13 (@Cash.Proof.aj (Scale.R g) q9 q17 q18)
                                                                                      have q20 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q6) => @Cash.Proof.certify _ q9 _ _ _ _ q19 q7
                                                                                      have q22 := @Cash.Proof.cLeaf (Scale.R g) q9 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q23 := @Cash.Proof.cLeaf (Scale.R g) q9 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                                      let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                                                      let q27 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) q26
                                                                                      have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) (Cash.Proof.normNeg _ _ _ q10 q24) (@Cash.Proof.ajs
                                                                                        (Scale.R g) q9 q25 q27)
                                                                                      have q29 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q3) => Cash.Proof.certify _ _ _ _ q28 q21
                                                                                      have q33 := fun (q31 : max q4 qi2 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q4 q5 _ q26 _
                                                                                        (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.aj _ _ _ _))
                                                                                        (@Cash.Proof.normNeg _ _ q5 _ q26 (@Cash.Proof.normAtom (Scale.R g) q9 q5) q23) (@Cash.Proof.ajs _ _ _ q26)) q31
                                                                                      have q36 := fun (q34 : max q4 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 q5 _ q26 _
                                                                                        (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normNeg _ _ q5 _ q26 (@Cash.Proof.normAtom (Scale.R g) q9 q5) q23) (@Cash.Proof.aj _ _ _ q26)) q34
                                                                                      have q37 := And.right (@Cash.Rules.max_rule (Scale.R g) q9 q4 qi2)
                                                                                      let q39 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                        (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                      have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 b _ q15 _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q9 b)
                                                                                        (@Cash.Proof.ajs _ _ _ q15)) (@Cash.Proof.normAtom (Scale.R g) q9 a) (@Cash.Proof.left1 _ _ q15 _ _ q39 _ (@Cash.Proof.aj _ _ _ _)
                                                                                        (@Cash.Proof.aj _ _ q15 q39))
                                                                                      have q41 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q42 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      have q44 := Cash.Proof.both _ _ _ _ _ _ _ q22 q43 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) (Cash.Proof.normNeg _ _ _ q40 q44) (@Cash.Proof.right1 _ _ _ _ q25 _ _
                                                                                        (@Cash.Proof.aj _ _ q25 _) (@Cash.Proof.aj _ _ _ _))
                                                                                      have q46 := And.left (@Cash.Rules.max_rule (Scale.R g) q9 q2 (qi2 + b))
                                                                                      have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 q46
                                                                                      have q49 := @Cash.Proof.cLeaf (Scale.R g) q9 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q50 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q51 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                      have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      have q53 := Cash.Proof.both _ _ _ _ _ _ _ q12 q52 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      have q54 := Cash.Proof.both _ _ _ _ _ _ _ q49 q53 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                      have q59 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q60 := Cash.Proof.both _ _ _ _ _ _ _ q22 q59 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
                                                                                      have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 b q58 q15 _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom (Scale.R g) q9 b)
                                                                                        (@Cash.Proof.ajs _ _ q58 q15)) q60
                                                                                      have q62 := @Cash.Proof.ajs (Scale.R g) q9 q25 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                        (Cash.Proof.pre qi2 1 Cash.Proof.eps)))
                                                                                      have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q3) q61 q62
                                                                                      have q64 := And.right (@Cash.Rules.max_rule (Scale.R g) q9 q2 (qi2 + b))
                                                                                      have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 (And.left q64)
                                                                                      have q66 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right1 _ _ q58 q26 _ _ q58 q23 (@Cash.Proof.azr _ _ q58)) (@Cash.Proof.aj (Scale.R g) q9 q15 q58)
                                                                                      have q67 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.node q15 q58) q18
                                                                                      have q71 := fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q17 q18)) => have q56 := (fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                        (Cash.Proof.node q26 q39)) => have q48 := (Cash.Proof.hadd _ _ _ _ _ q30 q38 (@Cash.Proof.both _ _ q17 q18 q26 q39 q15 _ _
                                                                                        (@Cash.Proof.left1 _ _ q15 _ q26 _ q15 q23 (@Cash.Proof.azr _ _ q15)) (@Cash.Proof.aj _ _ q18 q39) (@Cash.Proof.aj _ _ q15 _)) :);
                                                                                        have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q48 q54 :); (Cash.Proof.hfalse q55 :) :); have q70 := (fun
                                                                                        (q57 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q58 q26)) => have q68 := (Cash.Proof.hadd _ _ _ _ _ q30 q57
                                                                                        (Cash.Proof.left0 _ _ _ _ _ q66 q67) :); have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q65 q68 (@Cash.Proof.both _ _ _ q25 _ q18 _ _ _
                                                                                        (@Cash.Proof.both _ _ _ _ q15 q58 _ _ _ q49 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) q12 (@Cash.Proof.azl
                                                                                        (Scale.R g) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q69 :) :); (Or.elim (Or.imp q33 q36 (And.right q37)) q56 q70 :)
                                                                                      have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 qi2 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5)
                                                                                        (@Cash.Proof.normNeg _ _ qi2 q58 _ (@Cash.Proof.normAtom _ _ qi2) q59) (@Cash.Proof.ajs _ _ _ _)) (And.left q37)
                                                                                      have q76 := fun (q74 : max q2 (qi2 + b) = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q18 _ q40 q13
                                                                                        (@Cash.Proof.left1 _ _ q15 q39 q18 _ _ (@Cash.Proof.ajs _ _ q39 q18) (@Cash.Proof.aj _ _ q15 _))) q74
                                                                                      have q79 := fun (q77 : max q2 (qi2 + b) = qi2 + b) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q18 _
                                                                                        (@Cash.Proof.normAdd _ _ qi2 b q58 q15 _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom (Scale.R g) q9 b)
                                                                                        (@Cash.Proof.ajs _ _ q58 q15)) q13 q67) q77
                                                                                      have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q5) (@Cash.Proof.normNeg _ _ q4 q39 _ (@Cash.Proof.normAdd _ _ qi1 a _ _ q39
                                                                                        (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q9 a) (@Cash.Proof.aj _ _ _ _)) q43) (@Cash.Proof.aj _ _ _ _)
                                                                                      have q82 := And.left (@Cash.Rules.max_rule (Scale.R g) q9 q4 qi2)
                                                                                      have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 q82
                                                                                      have q90 := fun (q72 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q27 q25)) => have q84 := (Cash.Proof.hadd _ _ _ _ _ q72 q83
                                                                                        (@Cash.Proof.both _ _ q27 q25 _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q26 _ _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.azr _ _ _))
                                                                                        (@Cash.Proof.aj _ _ q25 _) (@Cash.Proof.aj _ _ _ _)) :); have q86 := (fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q15
                                                                                        (Cash.Proof.node q18 q39))) => have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q84 (@Cash.Proof.both _ _ q15 _ _ _ _ _ _ q22
                                                                                        (@Cash.Proof.both _ _ q18 q39 q25 _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) q43 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) (@Cash.Proof.azl
                                                                                        (Scale.R g) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q85 :) :); have q87 := (Or.resolve_left (Or.imp q76 q79 (And.right q64)) q86 :);
                                                                                        have q88 := (Cash.Proof.hadd _ _ _ _ _ q87 q72 (@Cash.Proof.both _ _ _ q18 q27 q25 _ _ _ (@Cash.Proof.both _ _ q15 q58 _ q26 _ _ _ q22
                                                                                        (@Cash.Proof.aj _ _ q58 q26) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) (@Cash.Proof.azr _ _ _)) :);
                                                                                        have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q73 q88 (@Cash.Proof.both _ _ _ _ q58 q26 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q23
                                                                                        (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q89 :)
                                                                                      have q92 := fun (q1 : ¬q3 = q6) => Or.elim (Or.imp q20 q29 (Cash.Proof.neCases _ _ _ q1)) q71 q90
                                                                                      exact Classical.byContradiction q92)
  rw [tail_eq,e,d_shift_shift,tail_eq]

theorem owe_triangle (a b : g.R) :
    X.owe Z (a+b) ≤ X.owe Y a + Y.owe Z b := by
  rw [← owe_shift,← owe_shift_shift X Y a b]
  let U := Y.shift b ⊔ Z
  have t := (X.shift b).owe_antitone _ U le_sup_left a
  have h := (X.shift b).owe_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)
  rw [owe_eq] at t
  change _ ≤ _ + (U.tr - Z.tr)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := owe (shift X b) Z a
   let q3 := owe (shift X b) (shift Y b) a
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R g) q5 (tr (shift (shift X b) a ⊔ U))
   let q7 := Cash.Proof.pre (tr Z) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (tr Z)) q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ q6 q9 (@Cash.Proof.ajs _ _ _ _)
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q11
   let q13 := Cash.Proof.pre (tr (shift (shift X b) a ⊔ U)) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q16 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.node q15 q14)
   have q17 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q14 q15) q16
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q10 q12 q17) h
   have q19 := @Cash.Proof.normAtom (Scale.R g) q5 (tr (shift Y b ⊔ Z))
   have q20 := Cash.Proof.normSub _ _ _ _ _ q19 q9 (@Cash.Proof.ajs _ _ _ _)
   let q21 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 := Cash.Proof.pre (tr (shift Y b ⊔ Z)) 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q25 := @Cash.Proof.ajs (Scale.R g) q5 q22 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q24)
   have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q20 q25
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q27 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (Cash.Proof.normNeg _ _ _ q26 q31) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q34 := Cash.Proof.normSub _ _ _ _ _ q6 (@Cash.Proof.normNeg _ _ _ q24 _ q19 q29) (@Cash.Proof.ajs _ _ q14 _)
   have q35 := @Cash.Proof.cLeaf (Scale.R g) q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf (Scale.R g) q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q38 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q14 q24 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q35 q36 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q39 := @Cash.Proof.aj (Scale.R g) q5 q24 (Cash.Proof.node q22 q37)
   have q40 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q22 q37) q39
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (Cash.Proof.normNeg _ _ _ q34 q38) q40
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 t
   have q45 := fun (q1 : ¬q2 ≤ q3 + (tr U - tr Z)) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE _ _ q2 _ q1) :); have q43 := (Cash.Proof.hadd _ _ _ _ _ q33 q42 (@Cash.Proof.both _ _ _ _ q24 _ _ _ _
     (@Cash.Proof.left1 _ _ _ _ q24 _ _ q35 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.both _ _ _ _ q22 q37 _ _ _ (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) (@Cash.Proof.aj _ _ _ q37) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
     have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q43 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q28 (@Cash.Proof.both _ _ q15 q14 _ q37 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q36 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z))
     (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

theorem tail_triangle (a b : g.R) :
    X.tail Z (a+b) ≤ X.tail Y a + Y.tail Z b := by
  rw [← tail_shift,← tail_shift_shift X Y a b]
  let U := Y.shift b ⊔ Z
  exact ((X.shift b).tail_bound Z ((X.shift b).shift a ⊔ U) le_sup_left
    (le_sup_right.trans le_sup_right)).trans
      ((d_triangle _ U Z).trans (add_le_add ((X.shift b).tail_antitone _ U le_sup_left a) le_rfl))

theorem owe_mono (h : X ≤ Z) (k : W ≤ Y) {a b : g.R} (m : a ≤ b) :
    X.owe Y a ≤ Z.owe W b :=
  (owe_antitone _ _ _ k a).trans
    (owe_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)


theorem tail_mono (h : X ≤ Z) (k : W ≤ Y) {a b : g.R} (m : a ≤ b) :
    X.tail Y a ≤ Z.tail W b :=
  (tail_antitone _ _ _ k a).trans
    (tail_bound _ _ _ ((shift_mono h m).trans le_sup_left) le_sup_right)

theorem d₁_triangle : X.d₁ Z ≤ X.d₁ Y + Y.d₁ Z := by
  unfold d₁
  have h := X.owe_triangle Y Z 0 0
  have k := Z.owe_triangle Y X 0 0
  simp only [add_zero] at h k
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Y Z 0)) (@Cash.Proof.ajs _ _ _ _)
   let q5 := Cash.Proof.pre (owe X Z 0) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Z 0)) q6
   let q8 := Cash.Proof.pre (owe X Y 0) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   let q11 := Cash.Proof.pre (owe Y Z 0) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q13 := @Cash.Proof.aj (Scale.R g) q3 q12 (Cash.Proof.node q9 q10)
   have q14 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q9 q10) q13
   have q15 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q7 q14) h
   have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Y X 0)) (@Cash.Proof.ajs _ _ q9 _)
   have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Y Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z Y 0)) (@Cash.Proof.aj _ _ q12 _)
   let q18 := Cash.Proof.pre (owe Y X 0) 1 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q20 := Cash.Proof.pre (owe Z Y 0) 1 Cash.Proof.eps
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q22 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q12 q19) (Cash.Proof.node q9 q21)
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q19 q12) (@Cash.Proof.aj (Scale.R g) q3 q9 q21) q22
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @Cash.Proof.cLeaf (Scale.R g) q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf (Scale.R g) q3 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q26 q29 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q31 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q16 q17 q23) q30
   have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z X 0)) (@Cash.Proof.ajs _ _ _ _)
   let q33 := Cash.Proof.pre (owe Z X 0) 1 Cash.Proof.eps
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q37 := Cash.Proof.node q34 q35
   have q38 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q34 q35) (@Cash.Proof.aj (Scale.R g) q3 q36 q37)
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q42 := Cash.Proof.node q40 q39
   have q43 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q39 q40) (@Cash.Proof.aj (Scale.R g) q3 q41 q42)
   have q44 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q36 q37) (Cash.Proof.node q41 q42)
   have q45 := Cash.Proof.normSub _ _ _ _ _ q32 q31 (Cash.Proof.both _ _ _ _ _ _ _ q38 q43 q44)
   have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z Y 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Y X 0)) (@Cash.Proof.ajs (Scale.R g) q3 q21 q19)
   have q48 := @Cash.Proof.cLeaf (Scale.R g) q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z X 0)) q48
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   let q51 := Cash.Proof.node q50 q19
   have q52 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q19 q50) (@Cash.Proof.aj (Scale.R g) q3 q51 q21)
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q47 q49 q52) k
   have q54 := @Cash.Proof.cLeaf (Scale.R g) q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q48 q54 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q56 := @Cash.Proof.left1 (Scale.R g) _ q36 q37 q51 Cash.Proof.z q36 q55 (@Cash.Proof.azr (Scale.R g) q3 q36)
   have q57 := @Cash.Proof.cLeaf (Scale.R g) q3 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.left0 (Scale.R g) _ q40 q39 q21 Cash.Proof.z q39 q57 (@Cash.Proof.azl (Scale.R g) q3 q39)
   let q59 := Cash.Proof.node q41 q39
   have q60 := @Cash.Proof.left1 (Scale.R g) _ q41 q42 q21 q39 q59 q58 (@Cash.Proof.aj (Scale.R g) q3 q41 q39)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q56 q60 (@Cash.Proof.aj (Scale.R g) q3 q36 q59)
   have q63 := fun (q1 : ¬owe X Z 0 + owe Z X 0 ≤ owe X Y 0 + owe Y X 0 + (owe Y Z 0 + owe Z Y 0)) => have q46 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 (Cash.Proof.hadd _ _ _ _ _ q46 q53 q61) (@Cash.Proof.both _ _ q12 _ q36 q59 _ _ _ q24 (@Cash.Proof.both _ _ q9 q10 q41 q39 _ _ _ q27 (@Cash.Proof.cLeaf _ _ q5 _ _ rfl)
     (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :)
   exact Classical.byContradiction q63)

theorem d₁_sort :
    (X ⊓ Y).d₁ (Z ⊓ W) + (X ⊔ Y).d₁ (Z ⊔ W) ≤ X.d₁ Z + Y.d₁ W := by
  unfold d₁
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := owe (X ⊓ Y) (Z ⊓ W) 0
   let q3 := owe (Z ⊓ W) (X ⊓ Y) 0
   let q4 := owe (X ⊔ Y) (Z ⊔ W) 0
   let q5 := owe (Z ⊔ W) (X ⊔ Y) 0
   have q6 := @Scale.instIsStrictOrderedRingR g
   let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (owe X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q7 (owe Y W 0)) (@Cash.Proof.ajs _ _ _ _)
   have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) (@Cash.Proof.normAtom (Scale.R g) q7 q4) (@Cash.Proof.ajs _ _ _ _)
   let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q11 q13 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   let q15 := Cash.Proof.pre (owe X Z 0) 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q19 := Cash.Proof.node q16 q17
   have q20 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q16 q17) (@Cash.Proof.aj (Scale.R g) q7 q18 q19)
   let q21 := Cash.Proof.pre (owe Y W 0) 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 := Cash.Proof.node q18 q19
   have q24 := Cash.Proof.left1 _ _ _ _ _ q20 (@Cash.Proof.aj (Scale.R g) q7 q22 q23)
   have q25 := @Cash.Proof.normSub _ q7 _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q9 q14) q24
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (@owe_sort g A V X Y Z W 0)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) (@Cash.Proof.normAtom (Scale.R g) q7 q3) (@Cash.Proof.ajs _ _ _ _)
   have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q4) (@Cash.Proof.normAtom (Scale.R g) q7 q5) (@Cash.Proof.ajs _ _ _ _)
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q31 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q33 := Cash.Proof.node q30 q29
   have q34 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q29 q30) (@Cash.Proof.aj (Scale.R g) q7 q32 q33)
   let q35 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q37 := @Cash.Proof.aj (Scale.R g) q7 q36 (Cash.Proof.node q32 q33)
   have q38 := Cash.Proof.normAdd _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q34 q37)
   have q39 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (owe X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q7 (owe Z X 0)) (@Cash.Proof.ajs _ _ q16 _)
   have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (owe Y W 0)) (@Cash.Proof.normAtom (Scale.R g) q7 (owe W Y 0)) (@Cash.Proof.aj _ _ q22 _)
   let q41 := Cash.Proof.pre (owe Z X 0) 1 Cash.Proof.eps
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   let q43 := Cash.Proof.pre (owe W Y 0) 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q22 q42) (Cash.Proof.node q16 q44)
   have q46 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q42 q22) (@Cash.Proof.aj (Scale.R g) q7 q16 q44) q45
   have q47 := @Cash.Proof.cLeaf (Scale.R g) q7 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q54 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q39 q40 q46) q53
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q57 := Cash.Proof.node q55 q29
   have q58 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q29 q55) (@Cash.Proof.aj (Scale.R g) q7 q56 q57)
   let q59 := Cash.Proof.node q56 q57
   have q60 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.aj (Scale.R g) q7 q30 q59)
   let q61 := Cash.Proof.node q30 q59
   have q62 := Cash.Proof.left1 _ _ _ _ _ q60 (@Cash.Proof.aj (Scale.R g) q7 q32 q61)
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   let q65 := Cash.Proof.node q36 q63
   have q66 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q36 q63) (@Cash.Proof.aj (Scale.R g) q7 q64 q65)
   have q67 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q64 q65) (Cash.Proof.node q32 q61)
   have q68 := Cash.Proof.normSub _ _ _ _ _ q38 q54 (Cash.Proof.both _ _ _ _ _ _ _ q66 q62 q67)
   have q70 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (owe Z X 0)) (@Cash.Proof.normAtom (Scale.R g) q7 (owe W Y 0)) (@Cash.Proof.aj (Scale.R g) q7 q42 q44)
   have q71 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (@Cash.Proof.normAtom (Scale.R g) q7 q5) (@Cash.Proof.aj (Scale.R g) q7 q36 q32)
   have q72 := @Cash.Proof.cLeaf (Scale.R g) q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf (Scale.R g) q7 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q76 := @Cash.Proof.both (Scale.R g) _ q36 q32 q74 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q73 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   let q77 := Cash.Proof.node q74 q42
   have q78 := @Cash.Proof.aj (Scale.R g) q7 q77 (Cash.Proof.node q75 q44)
   have q79 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q42 q74) (@Cash.Proof.ajs (Scale.R g) q7 q44 q75) q78
   have q80 := Cash.Proof.normSub _ _ _ _ _ q70 (Cash.Proof.normNeg _ _ _ q71 q76) q79
   have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (@owe_sort g A V Z W X Y 0)
   have q82 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q72 q82 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q84 := @Cash.Proof.left1 (Scale.R g) _ q64 q65 q77 Cash.Proof.z q64 q83 (@Cash.Proof.azr (Scale.R g) q7 q64)
   have q85 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := @Cash.Proof.left0 (Scale.R g) _ q55 q29 q44 Cash.Proof.z q29 q85 (@Cash.Proof.azl (Scale.R g) q7 q29)
   let q87 := Cash.Proof.node q56 q29
   have q88 := @Cash.Proof.left1 (Scale.R g) _ q56 q57 q44 q29 q87 q86 (@Cash.Proof.aj (Scale.R g) q7 q56 q29)
   have q89 := Cash.Proof.left1 _ _ _ _ _ q88 (@Cash.Proof.aj (Scale.R g) q7 q30 q87)
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q73 q89 (@Cash.Proof.azl _ _ _)
   let q91 := Cash.Proof.node q30 q87
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q84 q90 (@Cash.Proof.aj (Scale.R g) q7 q64 q91)
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := @Cash.Proof.both (Scale.R g) _ q16 q17 q56 q29 Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q94 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q96 := @Cash.Proof.both (Scale.R g) _ q18 q19 q30 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q93 q95 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q97 := @Cash.Proof.both (Scale.R g) _ q22 q23 q64 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q96 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q99 := fun (q1 : ¬q2 + q3 + (q4 + q5) ≤ owe X Z 0 + owe Z X 0 + (owe Y W 0 + owe W Y 0)) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.hadd _ _ _ _ _ q69 q81 q92) q97 :); (Cash.Proof.hfalse q98 :)
   exact Classical.byContradiction q99)

theorem d₁_add : (X+Z).d₁ (Y+W) ≤ X.d₁ Y + Z.d₁ W := by
  unfold d₁
  have h := X.owe_add Y Z W 0 0
  have k := Y.owe_add X W Z 0 0
  simp only [add_zero] at h k
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := owe (X + Z) (Y + W) 0
   let q3 := owe (Y + W) (X + Z) 0
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (owe X Y 0)) (@Cash.Proof.normAtom (Scale.R g) q5 (owe Z W 0)) (@Cash.Proof.ajs _ _ _ _)
   let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q8
   let q10 := Cash.Proof.pre (owe X Y 0) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q13 := Cash.Proof.pre (owe Z W 0) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @Cash.Proof.aj (Scale.R g) q5 q14 (Cash.Proof.node q11 q12)
   have q16 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q11 q12) q15
   have q17 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q9 q16) h
   have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (owe X Y 0)) (@Cash.Proof.normAtom (Scale.R g) q5 (owe Y X 0)) (@Cash.Proof.ajs _ _ q11 _)
   have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (owe Z W 0)) (@Cash.Proof.normAtom (Scale.R g) q5 (owe W Z 0)) (@Cash.Proof.aj _ _ q14 _)
   let q20 := Cash.Proof.pre (owe Y X 0) 1 Cash.Proof.eps
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q22 := Cash.Proof.pre (owe W Z 0) 1 Cash.Proof.eps
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q24 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node q14 q21) (Cash.Proof.node q11 q23)
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q21 q14) (@Cash.Proof.aj (Scale.R g) q5 q11 q23) q24
   have q26 := @Cash.Proof.cLeaf (Scale.R g) q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf (Scale.R g) q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q28 q31 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q33 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q18 q19 q25) q32
   have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.ajs _ _ _ _)
   let q35 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q39 := Cash.Proof.node q36 q37
   have q40 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q36 q37) (@Cash.Proof.aj (Scale.R g) q5 q38 q39)
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q44 := Cash.Proof.node q42 q41
   have q45 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q41 q42) (@Cash.Proof.aj (Scale.R g) q5 q43 q44)
   have q46 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node q38 q39) (Cash.Proof.node q43 q44)
   have q47 := Cash.Proof.normSub _ _ _ _ _ q34 q33 (Cash.Proof.both _ _ _ _ _ _ _ q40 q45 q46)
   have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (owe Y X 0)) (@Cash.Proof.normAtom (Scale.R g) q5 (owe W Z 0)) (@Cash.Proof.aj (Scale.R g) q5 q21 q23)
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q52 := @Cash.Proof.normNeg (Scale.R g) _ q3 q36 q51 (@Cash.Proof.normAtom (Scale.R g) q5 q3) q50
   let q53 := Cash.Proof.node q51 q21
   have q54 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q21 q51) (@Cash.Proof.aj (Scale.R g) q5 q53 q23)
   have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q49 q52 q54) k
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q50 q56 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q58 := @Cash.Proof.left1 (Scale.R g) _ q38 q39 q53 Cash.Proof.z q38 q57 (@Cash.Proof.azr (Scale.R g) q5 q38)
   have q59 := @Cash.Proof.cLeaf (Scale.R g) q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q60 := @Cash.Proof.left0 (Scale.R g) _ q42 q41 q23 Cash.Proof.z q41 q59 (@Cash.Proof.azl (Scale.R g) q5 q41)
   let q61 := Cash.Proof.node q43 q41
   have q62 := @Cash.Proof.left1 (Scale.R g) _ q43 q44 q23 q41 q61 q60 (@Cash.Proof.aj (Scale.R g) q5 q43 q41)
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q58 q62 (@Cash.Proof.aj (Scale.R g) q5 q38 q61)
   have q65 := fun (q1 : ¬q2 + q3 ≤ owe X Y 0 + owe Y X 0 + (owe Z W 0 + owe W Z 0)) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.hadd _ _ _ _ _ q48 q55 q63) (@Cash.Proof.both _ _ q14 _ q38 q61 _ _ _ q26 (@Cash.Proof.both _ _ q11 q12 q43 q41 _ _ _ q29 (@Cash.Proof.cLeaf _ _ q7 _ _ rfl)
     (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q64 :)
   exact Classical.byContradiction q65)

theorem d₁_seg {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) :
    (X.seg Z t).d₁ (Y.seg W t) ≤ (1-t)*X.d₁ Y + t*Z.d₁ W := by
  unfold d₁
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := owe (seg X Z t) (seg Y W t) 0
   let q3 := owe (seg Y W t) (seg X Z t) 0
   let q4 := owe Z W 0
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (owe X Y 0) 1 Cash.Proof.eps
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q7) rfl
   have q9 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q12 := Cash.Proof.pre t 1 q7
   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q14 := Cash.Proof.mulL _ _ _ _ _ _ q8 q10 (@Cash.Proof.aj (Scale.R g) q6 q11 q13)
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Y 0)) q14
   have q16 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q16) rfl
   have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.normAtom (Scale.R g) q6 q4) q17
   have q19 := Cash.Proof.normAdd _ _ _ _ _ q15 q18 (@Cash.Proof.left0 _ _ q11 q13 _ _ _ (@Cash.Proof.aj _ _ q11 _) (@Cash.Proof.aj _ _ _ q13))
   let q20 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q21
   let q23 := Cash.Proof.pre t 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q25 := Cash.Proof.node q11 q24
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q27 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q26 q25) q13
   have q28 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q25 q26) q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q22 q28) (@owe_seg _ A V X Y Z W 0 _ h k)
   let q30 := Cash.Proof.pre (owe Y X 0) 1 Cash.Proof.eps
   have q31 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q30)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
   let q33 := Cash.Proof.pre t 1 q30
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q10 (@Cash.Proof.ajs (Scale.R g) q6 q34 q13)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q30) rfl
   have q37 := Cash.Proof.mulR _ _ _ _ _ _ q36 q8 (@Cash.Proof.aj _ _ _ q11)
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q39 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q38 q11) (Cash.Proof.node q13 q34)
   have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAdd _ _ _ _ q11 _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Y 0)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ q11 _)) (Cash.Proof.mulL _ _ _ _ _ _ q37 q35 q39)
   have q41 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (owe W Z 0) 1 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q41) rfl
   let q43 := Cash.Proof.pre t 1 (Cash.Proof.pre (owe W Z 0) 1 Cash.Proof.eps)
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := Cash.Proof.mulR _ _ _ _ _ _ q17 q42 (@Cash.Proof.aj (Scale.R g) q6 q24 q44)
   have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.normAdd _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ _ _)) q45
   have q47 := Cash.Proof.normAdd _ _ _ _ _ q40 q46 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q38 q11 _ _ _ (@Cash.Proof.aj _ _ q11 _) (@Cash.Proof.aj _ _ q38 _)) (@Cash.Proof.aj _ _ _ _))
   have q48 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q53 := @Cash.Proof.both (Scale.R g) _ q24 q44 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q49 q53 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q48 q54 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf (Scale.R g) q6 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   have q60 := @Cash.Proof.both (Scale.R g) _ q13 q34 q58 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q55 q60 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q62 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 q3) (@Cash.Proof.aj _ _ _ _)
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q65 := Cash.Proof.node q64 (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43))
   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   let q67 := Cash.Proof.node q63 q65
   have q68 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q63 q65) (@Cash.Proof.aj (Scale.R g) q6 q66 q67)
   let q69 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   let q71 := Cash.Proof.node q59 q70
   have q72 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q70 q59) (@Cash.Proof.aj (Scale.R g) q6 q58 q71)
   have q73 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q66 q67) (Cash.Proof.node q58 q71)
   have q74 := Cash.Proof.normSub _ _ _ _ _ q62 (Cash.Proof.normNeg _ _ _ q47 q61) (Cash.Proof.both _ _ _ _ _ _ _ q68 q72 q73)
   have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R g) q6 (owe Y X 0)) (@Cash.Proof.mulL _ _ _ _ q38 q38 q34 _ q36 q32 (@Cash.Proof.aj _ _ q38 q34))
   have q77 := Cash.Proof.normAdd _ _ _ _ _ q76 (@Cash.Proof.normMul _ _ t _ _ _ q44 (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.normAtom _ _ _) q42) (@Cash.Proof.left0 _ _ q38 q34 q44 _ _ (@Cash.Proof.aj _ _ q38 q44)
     (@Cash.Proof.aj _ _ _ q34))
   have q78 := @Cash.Proof.cLeaf (Scale.R g) q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   have q80 := @Cash.Proof.normNeg (Scale.R g) _ q3 q70 q79 (@Cash.Proof.normAtom (Scale.R g) q6 q3) q78
   have q81 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q38 q44) (Cash.Proof.node q34 q79)
   have q82 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q34 q79) q81
   have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q77 q80 q82) (@owe_seg _ A V Y X W Z 0 _ h k)
   have q84 := @Cash.Proof.cLeaf (Scale.R g) q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q85 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := @Cash.Proof.left1 (Scale.R g) _ q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q44 Cash.Proof.z q52 q85 (@Cash.Proof.azr (Scale.R g) q6 q52)
   have q87 := Cash.Proof.left1 _ _ _ _ _ q86 (@Cash.Proof.aj (Scale.R g) q6 q64 q52)
   let q88 := Cash.Proof.node q64 q52
   have q89 := Cash.Proof.left1 _ _ _ _ _ q87 (@Cash.Proof.aj (Scale.R g) q6 q63 q88)
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q84 q89 (@Cash.Proof.azl _ _ _)
   have q91 := @Cash.Proof.cLeaf (Scale.R g) q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.both (Scale.R g) _ q59 q70 q34 q79 Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q78 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q93 := @Cash.Proof.left1 (Scale.R g) _ q58 q71 (Cash.Proof.node q34 q79) Cash.Proof.z q58 q92 (@Cash.Proof.azr (Scale.R g) q6 q58)
   have q94 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q63 q88) q58
   have q97 := fun (q1 : ¬q2 + q3 ≤ (1 - t) * (owe X Y 0 + owe Y X 0) + t * (q4 + owe W Z 0)) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (@Cash.Proof.negLE _ _ _ _ q1) :); have q95 := (Cash.Proof.hadd _ _ _ _ _ q75 q83
     (Cash.Proof.both _ _ _ _ _ _ _ q90 q93 q94) :); have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q95 (@Cash.Proof.both _ _ _ q13 _ q58 _ _ _ (@Cash.Proof.both _ _ q26 q25 q63 q88 _ _ _ (@Cash.Proof.cLeaf _ _ q20 _ _ rfl)
     (@Cash.Proof.both _ _ q11 q24 q64 q52 _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) q56 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :)
   exact Classical.byContradiction q97)

theorem tail_le_d : X.tail Y 0 ≤ X.d Y := by
  have h := X.tail_sum Y 0
  rw [shift_zero] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tail X Y 0
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q5
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q6 (@Cash.Proof.aj _ _ _ _)
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q10 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q9 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (@d_nonneg g A V X Y)
   have q14 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   let q16 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q17 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   let q20 := Cash.Proof.pre (d X Y) 1 q16
   have q21 := @Cash.Proof.aj (Scale.R g) q4 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q23 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y))
   have q24 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)) q15
   let q27 := tail Y X (-0)
   have q28 := Cash.Proof.preB q27 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q29
   have q31 := @Cash.Proof.ajs (Scale.R g) q4 q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q27 2 Cash.Proof.eps))
   have q32 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q27 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q35 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q26 q30 q31) q34
   have q36 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q23 q25) q35 (@Cash.Proof.ajs _ _ _ _)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 h
   have q38 := Cash.Proof.hadd _ _ _ _ _ q37 (@Cash.Proof.hsq _ _ _ _ q29) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q39 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q16)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q42 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps))
   have q46 := fun (q1 : ¬q2 ≤ d X Y) => have q8 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q13 := (Cash.Proof.hadd _ _ _ _ _ q8 q12 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q22 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q8 (Cash.Proof.mulR _ _ _ _ _ _ q15 q18 q21) :); have q43 := (Cash.Proof.hmul _ _ _ _ _ q12 q8
     (Cash.Proof.mulR _ _ _ _ _ _ q40 q41 q42) :); have q44 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q38 q43 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
     (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q44 (@Cash.Proof.both _ _ q19 _ _ _ _ _ _ q33 (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl
     (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q45 :)
   exact Classical.byContradiction q46)

theorem owe_le_d₁ : X.owe Y 0 ≤ X.d₁ Y := by unfold d₁; (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Scale.instIsStrictOrderedRingR g
                                                         let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                         have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                           (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (@owe_nonneg g A V Y X 0)
                                                         have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Y X 0)) (@Cash.Proof.ajs _ _ _ _)
                                                         have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe Y X 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe X Y 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                         have q9 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (owe Y X 0) 1 Cash.Proof.eps))
                                                         have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y 0)) (Cash.Proof.normNeg _ _ _ q5 q8) (Cash.Proof.right1 _ _ _ _ _ q7 q9)
                                                         have q13 := fun (q1 : ¬owe X Y 0 ≤ owe X Y 0 + owe Y X 0) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (@Cash.Proof.negLE _ _ _ _ q1) :);
                                                           (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q11 q6) :)
                                                         exact Classical.byContradiction q13)

theorem owe_le_tail (a : g.R) : X.owe Y a ≤ X.tail Y a * V.mass.sqrt :=
  (le_abs_self _).trans (abs_tr_sub ..)

set_option maxHeartbeats 4000000 in
theorem d₁_le_d : X.d₁ Y ≤ X.d Y * V.mass.sqrt := by
  have e : X.d Y = (X ⊔ Y).d (X ⊓ Y) := by
    apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
    (suffices q0 : ∀ (x y : Scale.R g), (x - y) ^ 2 = (max x y - min x y) ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
        have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
        have q3 := Joint.stat_d _ (Joint.rep_sup _ q1 q2) (Joint.rep_inf _ q1 q2)
        have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
        exact Joint.stat_eq _ (Joint.stat_d _ q1 q2) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro x y)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (x - y) ^ 2
     let q3 := max x y
     let q4 := (q3 - min x y) ^ 2
     have q6 := @Scale.instIsStrictOrderedRingR g
     let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
     let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     let q10 := Cash.Proof.pre (min x y) 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q12 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     let q14 := Cash.Proof.pre y 1 Cash.Proof.eps
     have q15 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
     have q17 := Cash.Proof.mulR _ _ _ _ _ _ q13 q16 (@Cash.Proof.aj _ _ _ _)
     have q18 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q14)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q20 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs _ _ _ _)
     let q23 := Cash.Proof.pre y 2 Cash.Proof.eps
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q25 := Cash.Proof.pre x 2 Cash.Proof.eps
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     let q27 := Cash.Proof.pre x 1 q14
     have q28 := @Cash.Proof.aLeaf (Scale.R g) q7 q27 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q29 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q24 q26) q28 (@Cash.Proof.aj _ _ _ _)
     have q30 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q17 q22 q29)
     have q32 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (min x y)) q32
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q33 (@Cash.Proof.aj (Scale.R g) q7 q34 q35)
     have q37 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q39 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q10)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
     let q41 := Cash.Proof.pre q3 2 Cash.Proof.eps
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q43 := Cash.Proof.pre q3 1 q10
     let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
     have q45 := Cash.Proof.mulR _ _ _ _ _ _ q38 q40 (@Cash.Proof.aj (Scale.R g) q7 q42 q44)
     have q46 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q10)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
     have q48 := Cash.Proof.preB (min x y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     let q50 := Cash.Proof.pre (min x y) 2 Cash.Proof.eps
     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     have q52 := @Cash.Proof.mulR (Scale.R g) _ q34 q35 q35 q44 q51 (Cash.Proof.node q51 q44) q47 q49 (@Cash.Proof.ajs (Scale.R g) q7 q44 q51)
     have q53 := @Cash.Proof.aLeaf (Scale.R g) q7 q43 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q54 := Cash.Proof.leaf ⟨0, 2, 0⟩ q43
     have q55 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q42 q51) q54
     have q56 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q42 q51) q53 q55
     have q57 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q36) (Cash.Proof.mulL _ _ _ _ _ _ q45 q52 q56)
     have q58 := @Cash.Proof.cLeaf (Scale.R g) q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 y) q58
     let q60 := Cash.Proof.pre x 1 Cash.Proof.eps
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 x) q59 (@Cash.Proof.ajs (Scale.R g) q7 q61 q62)
     have q64 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q63) (@Cash.Proof.mulL _ _ q62 q61 _ _ _ _ (@Cash.Proof.mulR _ _ q62 q61 q62 q24 _ _ (@Cash.Proof.mLeaf _ _ q14 q14 q23 _ _ _ q12 rfl)
       (@Cash.Proof.mLeaf _ _ q14 q60 q27 _ _ _ q15 rfl) (@Cash.Proof.aj _ _ q24 _)) (@Cash.Proof.mulR _ _ q62 q61 q61 _ q26 _ (@Cash.Proof.mLeaf _ _ q60 q14 q27 _ _ _ q18 rfl) (@Cash.Proof.mLeaf _ _ q60 q60 q25 _ _ _ q20 rfl)
       (@Cash.Proof.ajs _ _ _ q26)) q29)
     have q65 := @Cash.Proof.cLeaf (Scale.R g) q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.cLeaf (Scale.R g) q7 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q68 := @Cash.Proof.cLeaf (Scale.R g) q7 q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q70 := Cash.Proof.normSub _ _ _ _ _ q57 (Cash.Proof.normNeg _ _ _ q64 q69) (@Cash.Proof.both _ _ _ q54 _ _ _ _ _ (@Cash.Proof.both _ _ q42 q51 _ _ _ _ _ (@Cash.Proof.aj _ _ q42 _) (@Cash.Proof.ajs _ _ q51 _)
       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.ajs _ _ q54 _) (@Cash.Proof.aj _ _ _ _))
     have q71 := fun (q31 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q70 q31
     have q73 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := @Cash.Proof.cLeaf (Scale.R g) q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q76 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     let q79 := Cash.Proof.leaf ⟨2, 0, 0⟩ q43
     have q80 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q42 q51) q54 (Cash.Proof.node q77 q78) q79 Cash.Proof.z Cash.Proof.z Cash.Proof.z q75 q76 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q81 := Cash.Proof.normSub _ _ _ _ _ q64 (Cash.Proof.normNeg _ _ _ q57 q80) (@Cash.Proof.both _ _ _ _ _ q79 _ _ _ (@Cash.Proof.both _ _ q24 q26 q77 q78 _ _ _ (@Cash.Proof.ajs _ _ q24 q77) (@Cash.Proof.aj _ _ q26 q78)
       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q79) (@Cash.Proof.aj _ _ _ _))
     have q82 := fun (q72 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ q81 q72
     let q84 := Cash.Proof.leaf ⟨0, 2, 0⟩ q27
     have q85 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 x y)
     have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ y _ _ q35 _ (@Cash.Proof.normAtom (Scale.R g) q7 y) q33 (@Cash.Proof.aj _ _ _ q35)) (And.left q85)
     have q87 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 x y)
     have q88 := @Cash.Proof.cLeaf (Scale.R g) q7 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 x) q88
     let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
     have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q89 (@Cash.Proof.aj (Scale.R g) q7 q34 q90)
     have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 q87
     have q93 := Cash.Proof.hadd _ _ _ _ _ q86 q92 (@Cash.Proof.both _ _ _ q35 q34 q90 _ _ _ (@Cash.Proof.ajs _ _ _ q34) (@Cash.Proof.ajs _ _ q35 q90) (@Cash.Proof.aj _ _ _ _))
     have q94 := And.left (@Cash.Rules.min_rule (Scale.R g) q7 x y)
     have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ x _ q61 q35 _ (@Cash.Proof.normAtom (Scale.R g) q7 x) q33 (@Cash.Proof.aj _ _ q61 q35)) q94
     have q96 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 x y)
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 y q34 q62 _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q59 (@Cash.Proof.aj _ _ q34 q62)) (And.left q96)
     have q98 := Cash.Proof.hadd _ _ _ _ _ q95 q97 (@Cash.Proof.ajs _ _ _ _)
     have q99 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q8)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
     have q101 := Cash.Proof.mulR _ _ _ _ _ _ q38 q100 (@Cash.Proof.aj _ _ q42 _)
     have q102 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q12 rfl
     have q105 := Cash.Proof.mulR _ _ _ _ _ _ q103 q104 (@Cash.Proof.ajs _ _ _ _)
     have q106 := Cash.Proof.mulL _ _ _ _ _ _ q101 q105 (@Cash.Proof.both _ _ q42 _ _ _ _ _ _ (@Cash.Proof.aj _ _ q42 _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
     have q107 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q8)
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
     have q109 := Cash.Proof.mulR _ _ _ _ _ _ q108 q40 (@Cash.Proof.ajs _ _ _ q44)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     have q111 := Cash.Proof.preL y _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q10)
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q111 rfl
     have q113 := Cash.Proof.mulR _ _ _ _ _ _ q110 q112 (@Cash.Proof.ajs _ _ _ _)
     let q114 := Cash.Proof.pre x 1 q8
     let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
     let q116 := Cash.Proof.node q44 q115
     let q117 := Cash.Proof.pre y 1 q10
     let q118 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
     let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q120 := @Cash.Proof.ajs (Scale.R g) q7 q116 (Cash.Proof.node q118 q119)
     have q121 := Cash.Proof.mulR _ _ _ _ _ _ q106 (Cash.Proof.mulL _ _ _ _ _ _ q109 q113 q120) (@Cash.Proof.aj _ _ _ _)
     have q122 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
     have q124 := Cash.Proof.mulL _ _ _ _ _ _ q123 q47 (@Cash.Proof.ajs _ _ _ q44)
     have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q126 := Cash.Proof.preR y _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q10)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q126 rfl
     have q128 := Cash.Proof.mulL _ _ _ _ _ _ q125 q127 (@Cash.Proof.ajs _ _ q119 _)
     let q129 := Cash.Proof.node q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
     let q131 := Cash.Proof.node q130 q119
     have q132 := Cash.Proof.mulR _ _ _ _ _ _ q124 q128 (@Cash.Proof.ajs (Scale.R g) q7 q129 q131)
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
     have q134 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q10)
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q134 rfl
     have q136 := Cash.Proof.mulR _ _ _ _ _ _ q133 q135 (@Cash.Proof.aj _ _ _ _)
     have q137 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q10)
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q137 rfl
     have q139 := Cash.Proof.mulR _ _ _ _ _ _ q138 q49 (@Cash.Proof.ajs _ _ _ q51)
     let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     let q141 := Cash.Proof.pre x 1 q10
     have q142 := @Cash.Proof.cLeaf (Scale.R g) q7 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q143 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q140 q51) q142 (@Cash.Proof.azr _ _ _)
     have q144 := Cash.Proof.mulR _ _ _ _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q136 q139 q143) (@Cash.Proof.ajs _ _ _ _)
     let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q146 := Cash.Proof.node q42 q145
     let q147 := Cash.Proof.node q140 q51
     have q148 := @Cash.Proof.cLeaf (Scale.R g) q7 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q149 := @Cash.Proof.aLeaf (Scale.R g) q7 q27 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q150 := Cash.Proof.both _ _ _ _ _ _ _ q148 q149 (@Cash.Proof.azl _ _ _)
     have q151 := @Cash.Proof.cLeaf (Scale.R g) q7 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q152 := Cash.Proof.both _ _ _ _ _ _ _ q53 q151 (@Cash.Proof.azr (Scale.R g) q7 q54)
     let q153 := Cash.Proof.leaf ⟨2, 0, 0⟩ q27
     have q154 := Cash.Proof.both _ _ _ _ _ _ _ q150 q152 (@Cash.Proof.aj (Scale.R g) q7 q153 q54)
     have q155 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q146 q147) (Cash.Proof.node q153 q54)
     have q156 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q146 q147) q154 q155
     have q157 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q93 q98 (Cash.Proof.mulL _ _ _ _ _ _ q121 q144 q156)
     have q158 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q159 := @Cash.Proof.both (Scale.R g) _ q84 q79 q153 q54 Cash.Proof.z Cash.Proof.z Cash.Proof.z q68 q158 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q160 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q161 := Cash.Proof.both _ _ _ _ _ _ _ q160 q65 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q162 := @Cash.Proof.cLeaf (Scale.R g) q7 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ q66 q162 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q164 := Cash.Proof.both _ _ _ _ _ _ _ q161 q163 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q165 := Cash.Proof.both _ _ _ _ _ _ _ q164 q159 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q167 := fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q77 q24) (Cash.Proof.node q26 q78)) (Cash.Proof.node q84 q79))) =>
       have q166 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q83 q157 q165 :); (Cash.Proof.hfalse q166 :)
     have q169 := Cash.Proof.hadd _ _ _ _ _ q95 q92 (@Cash.Proof.right1 _ _ q34 q90 _ q35 _ (@Cash.Proof.left0 _ _ q61 q35 q90 _ q35 q88 (@Cash.Proof.azl _ _ q35)) (@Cash.Proof.aj (Scale.R g) q7 q34 q35))
     have q170 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q171 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q170 q171 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q43) (@Eq.refl Bool true)
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q41) rfl
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q50) rfl
     have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj (Scale.R g) q7 q77 q78)
     have q178 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q77 q78) q79
     have q180 := @Cash.Proof.left1 (Scale.R g) _ q153 q54 q79 Cash.Proof.z q153 q76 (@Cash.Proof.azr (Scale.R g) q7 q153)
     have q181 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl (Scale.R g) q7 q145)
     have q182 := Cash.Proof.left1 _ _ _ _ _ q74 (@Cash.Proof.azr (Scale.R g) q7 q140)
     have q183 := Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@Cash.Proof.aj (Scale.R g) q7 q145 q140)
     have q184 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q145 q140) q153
     let q190 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 rfl
     have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q12 rfl
     have q193 := Cash.Proof.mulR _ _ _ _ _ _ q191 q192 (@Cash.Proof.ajs _ _ _ q24)
     let q194 := Cash.Proof.pre y 1 q8
     have q195 := @Cash.Proof.aLeaf (Scale.R g) q7 q194 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q42 q24) q195 (@Cash.Proof.aj _ _ _ _)
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
     have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q111 rfl
     have q199 := Cash.Proof.mulR _ _ _ _ _ _ q197 q198 (@Cash.Proof.ajs _ _ _ q130)
     let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     let q201 := Cash.Proof.node q130 q200
     have q202 := Cash.Proof.mulL _ _ _ _ _ _ q109 q199 (@Cash.Proof.ajs (Scale.R g) q7 q116 q201)
     let q203 := Cash.Proof.node q42 q24
     let q204 := Cash.Proof.leaf ⟨0, 2, 0⟩ q194
     let q205 := Cash.Proof.node q201 q116
     have q206 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q203 q204) q205
     have q207 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q101 q193 q196) q202 q206
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
     have q209 := Cash.Proof.mulL _ _ _ _ _ _ q208 q47 (@Cash.Proof.ajs (Scale.R g) q7 q115 q44)
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q211 := Cash.Proof.mulL _ _ _ _ _ _ q210 q127 (@Cash.Proof.ajs (Scale.R g) q7 q200 q130)
     let q212 := Cash.Proof.node q61 q35
     have q213 := @Cash.Proof.mulR (Scale.R g) _ q34 q62 q212 q116 q201 q205 q209 q211 (@Cash.Proof.ajs (Scale.R g) q7 q116 q201)
     have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q134 rfl
     have q216 := Cash.Proof.mulR _ _ _ _ _ _ q214 q215 (@Cash.Proof.aj _ _ q26 _)
     have q217 := @Cash.Proof.aLeaf (Scale.R g) q7 q141 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q218 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q26 q51) q217 (@Cash.Proof.aj _ _ _ _)
     let q219 := Cash.Proof.node q26 q51
     let q220 := Cash.Proof.leaf ⟨0, 2, 0⟩ q141
     let q221 := Cash.Proof.node q219 q220
     have q222 := Cash.Proof.mulR _ _ _ _ _ _ q213 (Cash.Proof.mulL _ _ _ _ _ _ q216 q139 q218) (@Cash.Proof.ajs (Scale.R g) q7 q205 q221)
     let q223 := Cash.Proof.node q204 q221
     have q224 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q204 q221) (@Cash.Proof.aj (Scale.R g) q7 q203 q223)
     have q225 := @Cash.Proof.aLeaf (Scale.R g) q7 q117 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q226 := Cash.Proof.both _ _ _ _ _ _ _ q225 q28 (@Cash.Proof.aj _ _ _ q84)
     have q227 := @Cash.Proof.aLeaf (Scale.R g) q7 q114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q228 := Cash.Proof.both _ _ _ _ _ _ _ q53 q227 (@Cash.Proof.aj _ _ q54 _)
     let q229 := Cash.Proof.leaf ⟨2, 0, 0⟩ q117
     let q230 := Cash.Proof.node q229 q84
     let q231 := Cash.Proof.node q54 (Cash.Proof.leaf ⟨2, 0, 0⟩ q114)
     have q232 := Cash.Proof.both _ _ _ _ _ _ _ q226 q228 (@Cash.Proof.aj (Scale.R g) q7 q230 q231)
     have q233 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q203 q223) (Cash.Proof.node q230 q231)
     have q234 := Cash.Proof.mulL _ _ _ _ _ _ q207 q222 (Cash.Proof.both _ _ _ _ _ _ _ q224 q232 q233)
     have q236 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 x) q33 (@Cash.Proof.aj (Scale.R g) q7 q61 q35)
     have q238 := fun (q235 : min x y = x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q236 q235
     have q241 := fun (q239 : min x y = y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ y _ q190 q35 _ (@Cash.Proof.normAtom (Scale.R g) q7 y) q33 (@Cash.Proof.aj _ _ q190 q35)) q239
     have q244 := @Cash.Proof.cLeaf (Scale.R g) q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q245 := Cash.Proof.both _ _ _ _ _ _ _ q244 q32 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q14) rfl
     have q247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q10) rfl
     have q248 := Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@Cash.Proof.aj (Scale.R g) q7 q62 q11)
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q50) rfl
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q141) rfl
     have q255 := Cash.Proof.mulL _ _ _ _ _ _ q253 q254 (@Cash.Proof.aj _ _ _ _)
     have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q43) rfl
     have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q114) rfl
     let q258 := Cash.Proof.leaf ⟨0, 2, 0⟩ q114
     have q259 := Cash.Proof.mulL _ _ _ _ _ _ q256 q257 (@Cash.Proof.aj (Scale.R g) q7 q79 q258)
     let q260 := Cash.Proof.leaf ⟨2, 0, 0⟩ q141
     let q261 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q50) q260
     let q262 := Cash.Proof.node q79 q258
     have q263 := Cash.Proof.mulL _ _ _ _ _ _ q255 q259 (@Cash.Proof.aj (Scale.R g) q7 q261 q262)
     have q266 := fun (q264 : max x y = x) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ x q3 q61 q9 _ (@Cash.Proof.normAtom (Scale.R g) q7 x) (@Cash.Proof.normNeg _ _ q3 q34 q9 (@Cash.Proof.normAtom
       (Scale.R g) q7 q3) q170) (@Cash.Proof.ajs _ _ q61 q9)) q264
     have q269 := fun (q267 : max x y = y) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ y q3 q190 q9 _ (@Cash.Proof.normAtom (Scale.R g) q7 y) (@Cash.Proof.normNeg _ _ q3 q34 q9 (@Cash.Proof.normAtom
       (Scale.R g) q7 q3) q170) (@Cash.Proof.ajs _ _ q190 q9)) q267
     let q271 := Cash.Proof.node q9 q61
     have q273 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q274 := Cash.Proof.both _ _ _ _ _ _ _ q273 q88 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q278 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q8) rfl
     have q279 := Cash.Proof.mulL _ _ _ _ _ _ q278 q246 (@Cash.Proof.aj (Scale.R g) q7 q34 q62)
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q41) rfl
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q194) rfl
     have q283 := Cash.Proof.mulL _ _ _ _ _ _ q281 q282 (@Cash.Proof.aj _ _ _ _)
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q117) rfl
     have q285 := Cash.Proof.mulL _ _ _ _ _ _ q284 q256 (@Cash.Proof.aj _ _ _ q79)
     let q286 := Cash.Proof.leaf ⟨0, 2, 0⟩ q41
     let q287 := Cash.Proof.leaf ⟨2, 0, 0⟩ q194
     let q288 := Cash.Proof.leaf ⟨0, 2, 0⟩ q117
     have q289 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q286 q287) (Cash.Proof.node q288 q79)
     let q291 := Cash.Proof.node q287 q261
     have q292 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q261 q287) (@Cash.Proof.aj (Scale.R g) q7 q286 q291)
     have q293 := @Cash.Proof.aLeaf (Scale.R g) q7 q43 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     let q294 := Cash.Proof.leaf ⟨4, 0, 0⟩ q43
     have q295 := Cash.Proof.left0 _ _ _ _ _ q293 (@Cash.Proof.aj (Scale.R g) q7 q294 q258)
     let q296 := Cash.Proof.node q294 q258
     have q297 := Cash.Proof.right1 _ _ _ _ _ q295 (@Cash.Proof.aj (Scale.R g) q7 q288 q296)
     have q298 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q286 q291) (Cash.Proof.node q288 q296)
     have q300 := @Cash.Proof.aLeaf (Scale.R g) q7 q50 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q301 := Cash.Proof.left1 _ _ _ _ _ q300 (@Cash.Proof.aj (Scale.R g) q7 q140 q78)
     let q302 := Cash.Proof.node q140 q78
     have q303 := Cash.Proof.right0 _ _ _ _ _ q301 (@Cash.Proof.aj (Scale.R g) q7 q302 q260)
     let q304 := Cash.Proof.node q302 q260
     have q305 := Cash.Proof.right1 _ _ _ _ _ q303 (@Cash.Proof.aj (Scale.R g) q7 q287 q304)
     have q306 := @Cash.Proof.aLeaf (Scale.R g) q7 q41 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q307 := Cash.Proof.left0 _ _ _ _ _ q306 (@Cash.Proof.aj (Scale.R g) q7 q77 q145)
     let q308 := Cash.Proof.node q77 q145
     let q309 := Cash.Proof.node q287 q304
     have q310 := Cash.Proof.both _ _ _ _ _ _ _ q307 q305 (@Cash.Proof.aj (Scale.R g) q7 q308 q309)
     have q311 := @Cash.Proof.aLeaf (Scale.R g) q7 q43 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q312 := @Cash.Proof.right0 (Scale.R g) _ q294 q258 q54 q79 q262 q311 (@Cash.Proof.aj (Scale.R g) q7 q79 q258)
     let q313 := Cash.Proof.node q288 q153
     have q314 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q153 q288) q312 (@Cash.Proof.aj (Scale.R g) q7 q313 q262)
     have q315 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q308 q309) (Cash.Proof.node q313 q262)
     have q317 := Cash.Proof.both _ _ _ _ _ _ _ q73 q65 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q318 := @Cash.Proof.cLeaf (Scale.R g) q7 q194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q319 := Cash.Proof.both _ _ _ _ _ _ _ q66 q74 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q320 := @Cash.Proof.cLeaf (Scale.R g) q7 q141 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q321 := Cash.Proof.both _ _ _ _ _ _ _ q319 q320 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q322 := @Cash.Proof.both (Scale.R g) _ q204 q221 q287 q304 Cash.Proof.z Cash.Proof.z Cash.Proof.z q318 q321 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q323 := @Cash.Proof.both (Scale.R g) _ q203 q223 q308 q309 Cash.Proof.z Cash.Proof.z Cash.Proof.z q317 q322 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q324 := @Cash.Proof.cLeaf (Scale.R g) q7 q117 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q325 := Cash.Proof.both _ _ _ _ _ _ _ q324 q68 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q326 := @Cash.Proof.cLeaf (Scale.R g) q7 q114 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q327 := Cash.Proof.both _ _ _ _ _ _ _ q76 q326 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q328 := Cash.Proof.both _ _ _ _ _ _ _ q325 q327 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q329 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q203 q223) (Cash.Proof.node q230 q231) (Cash.Proof.node q308 q309) (Cash.Proof.node q313 q262) Cash.Proof.z Cash.Proof.z Cash.Proof.z q323 q328 (@Cash.Proof.azl
       (Scale.R g) q7 Cash.Proof.z)
     have q335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q60) rfl
     have q336 := Cash.Proof.mulL _ _ _ _ _ _ q335 q247 (@Cash.Proof.aj (Scale.R g) q7 q90 q11)
     have q337 := @Cash.Proof.cLeaf (Scale.R g) q7 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q338 := Cash.Proof.both _ _ _ _ _ _ _ q337 q32 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q126 rfl
     have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q137 rfl
     have q344 := Cash.Proof.mulR _ _ _ _ _ _ q342 q343 (@Cash.Proof.ajs _ _ q118 _)
     let q345 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
     let q346 := Cash.Proof.node q118 q200
     have q347 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q24 q345) q346
     have q348 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q24 q345) (@Cash.Proof.ajs (Scale.R g) q7 q200 q118) q347
     let q350 := Cash.Proof.leaf ⟨1, 0, 0⟩ q194
     let q351 := Cash.Proof.node q51 q345
     let q352 := Cash.Proof.node q350 q351
     have q353 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q350 q351) (@Cash.Proof.aj (Scale.R g) q7 q24 q352)
     have q354 := @Cash.Proof.aLeaf (Scale.R g) q7 q117 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q355 := Cash.Proof.node q288 q200
     have q356 := @Cash.Proof.left0 (Scale.R g) _ q118 q200 q118 q288 q355 q354 (@Cash.Proof.aj (Scale.R g) q7 q288 q200)
     have q357 := Cash.Proof.right0 _ _ _ _ _ q356 (@Cash.Proof.aj (Scale.R g) q7 q355 q44)
     have q358 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q24 q352) (Cash.Proof.node q355 q44)
     have q359 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ q190 _ q346 _ (@Cash.Proof.mulR _ _ q34 q190 q190 _ q24 _ q103 q13 (@Cash.Proof.ajs _ _ _ q24)) (@Cash.Proof.mulR _ _ q90 q35 q190 q200 q118 q346 q16 q112
       (@Cash.Proof.ajs (Scale.R g) q7 q200 q118)) (@Cash.Proof.aj _ _ _ q346)) (@Cash.Proof.mulR _ _ _ _ q35 _ _ _ (@Cash.Proof.mulR _ _ q34 q190 q35 q44 q118 _ q47 q342 (@Cash.Proof.ajs _ _ q44 q118))
       (@Cash.Proof.mulR _ _ q90 q35 q35 q345 q51 _ q343 q49 (@Cash.Proof.ajs _ _ q345 q51)) (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.both _ _ _ _ _ _ _ q353 q357 q358)
     have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q23) rfl
     have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q194) rfl
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q141) rfl
     have q363 := Cash.Proof.mulL _ _ _ _ _ _ q176 q362 (@Cash.Proof.aj _ _ q78 _)
     let q364 := Cash.Proof.leaf ⟨0, 1, 0⟩ q194
     let q365 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
     let q366 := Cash.Proof.node q78 q365
     have q367 := Cash.Proof.mulL _ _ _ _ _ _ q361 q363 (@Cash.Proof.aj (Scale.R g) q7 q364 q366)
     have q368 := @Cash.Proof.aj (Scale.R g) q7 q145 (Cash.Proof.node q364 q366)
     have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q43) rfl
     have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q117) rfl
     have q371 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q27) rfl
     have q372 := Cash.Proof.mulL _ _ _ _ _ _ q370 q371 (@Cash.Proof.aj (Scale.R g) q7 q229 q119)
     let q373 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
     have q374 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q229 q119) q373
     have q375 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q360 q367 q368) (Cash.Proof.mulL _ _ _ _ _ _ q372 q369 q374) (@Cash.Proof.aj _ _ _ _)
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q41) rfl
     have q378 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q23) rfl
     let q379 := Cash.Proof.leaf ⟨1, 0, 1⟩ q41
     let q380 := Cash.Proof.leaf ⟨0, 1, 1⟩ q23
     have q381 := Cash.Proof.mulL _ _ _ _ _ _ q377 q378 (@Cash.Proof.aj (Scale.R g) q7 q379 q380)
     have q382 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q25) rfl
     have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q50) rfl
     let q384 := Cash.Proof.leaf ⟨0, 1, 1⟩ q25
     let q385 := Cash.Proof.leaf ⟨1, 0, 1⟩ q50
     have q386 := Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@Cash.Proof.aj (Scale.R g) q7 q384 q385)
     let q387 := Cash.Proof.node q379 q380
     let q388 := Cash.Proof.node q384 q385
     have q389 := Cash.Proof.mulL _ _ _ _ _ _ q381 q386 (@Cash.Proof.aj (Scale.R g) q7 q387 q388)
     have q390 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q27) rfl
     have q391 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q43) rfl
     have q392 := @Cash.Proof.mulL (Scale.R g) _ q153 q54 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q119 q44 (Cash.Proof.node q119 q44) q390 q391 (@Cash.Proof.aj (Scale.R g) q7 q119 q44)
     have q393 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q387 q388) (Cash.Proof.node q119 q44)
     have q396 := Cash.Proof.mulL _ _ _ _ _ _ q175 q362 (@Cash.Proof.aj (Scale.R g) q7 q77 q365)
     have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q114) rfl
     have q398 := Cash.Proof.mulL _ _ _ _ _ _ q369 q397 (@Cash.Proof.aj (Scale.R g) q7 q373 q115)
     let q399 := Cash.Proof.node q373 q115
     have q400 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q77 q365) q399
     have q402 := @Cash.Proof.aLeaf (Scale.R g) q7 q41 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q403 := Cash.Proof.leaf ⟨0, 1, 1⟩ q41
     have q404 := Cash.Proof.left0 _ _ _ _ _ q402 (@Cash.Proof.aj (Scale.R g) q7 q403 q380)
     let q405 := Cash.Proof.node q403 q380
     let q406 := Cash.Proof.node q388 q365
     have q407 := Cash.Proof.both _ _ _ _ _ _ _ q404 (@Cash.Proof.aj (Scale.R g) q7 q388 q365) (@Cash.Proof.aj (Scale.R g) q7 q405 q406)
     have q408 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q409 := @Cash.Proof.right0 (Scale.R g) _ q373 q115 q44 Cash.Proof.z q115 q408 (@Cash.Proof.azl (Scale.R g) q7 q115)
     have q410 := @Cash.Proof.left1 (Scale.R g) _ q119 q44 q399 q115 (Cash.Proof.node q119 q115) q409 (@Cash.Proof.aj (Scale.R g) q7 q119 q115)
     have q411 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q405 q406) (Cash.Proof.node q119 q115)
     have q413 := @Cash.Proof.aLeaf (Scale.R g) q7 q50 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q414 := @Cash.Proof.aj (Scale.R g) q7 q384 (Cash.Proof.leaf ⟨0, 1, 1⟩ q50)
     let q415 := Cash.Proof.node q384 (Cash.Proof.leaf ⟨0, 1, 1⟩ q50)
     have q416 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q413 q414) q217 (@Cash.Proof.aj (Scale.R g) q7 q415 q220)
     let q417 := Cash.Proof.node q415 q220
     have q418 := Cash.Proof.left1 _ _ _ _ _ q416 (@Cash.Proof.aj (Scale.R g) q7 q364 q417)
     have q419 := @Cash.Proof.aLeaf (Scale.R g) q7 q23 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
     have q420 := @Cash.Proof.aj (Scale.R g) q7 q403 (Cash.Proof.leaf ⟨0, 3, 1⟩ q23)
     let q421 := Cash.Proof.node q403 (Cash.Proof.leaf ⟨0, 3, 1⟩ q23)
     let q422 := Cash.Proof.node q364 q417
     have q423 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q419 q420) q418 (@Cash.Proof.aj (Scale.R g) q7 q421 q422)
     let q424 := Cash.Proof.node q229 q153
     have q425 := @Cash.Proof.left1 (Scale.R g) _ q229 q119 q119 q153 q424 q149 (@Cash.Proof.aj (Scale.R g) q7 q229 q153)
     have q426 := Cash.Proof.both _ _ _ _ _ _ _ q425 (@Cash.Proof.aj (Scale.R g) q7 q373 q115) (@Cash.Proof.aj (Scale.R g) q7 q424 q399)
     have q427 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q421 q422) (Cash.Proof.node q424 q399)
     have q429 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q430 := Cash.Proof.mulR _ _ _ _ _ _ q38 q429 (@Cash.Proof.aj (Scale.R g) q7 q42 q350)
     have q431 := Cash.Proof.mulR _ _ _ _ _ _ q103 q13 (@Cash.Proof.ajs (Scale.R g) q7 q350 q24)
     have q432 := @Cash.Proof.aLeaf (Scale.R g) q7 q194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q433 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q42 q24) q432 (@Cash.Proof.aj (Scale.R g) q7 q203 q287)
     have q434 := Cash.Proof.mulR _ _ _ _ _ _ q16 q112 (@Cash.Proof.ajs (Scale.R g) q7 q200 q118)
     have q435 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q107 rfl
     have q436 := Cash.Proof.mulR _ _ _ _ _ _ q435 q40 (@Cash.Proof.ajs _ _ _ q44)
     have q437 := Cash.Proof.mulL _ _ _ _ _ _ q436 q434 (@Cash.Proof.ajs (Scale.R g) q7 q129 q346)
     let q438 := Cash.Proof.node q346 q129
     have q439 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q203 q287) q438
     have q440 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q430 q431 q433) q437 q439
     have q441 := Cash.Proof.mulL _ _ _ _ _ _ q19 q342 (@Cash.Proof.ajs (Scale.R g) q7 q200 q118)
     have q442 := Cash.Proof.mulR _ _ _ _ _ _ q124 q441 (@Cash.Proof.ajs (Scale.R g) q7 q129 q346)
     have q443 := Cash.Proof.mulR _ _ _ _ _ _ q343 q49 (@Cash.Proof.ajs (Scale.R g) q7 q345 q51)
     have q444 := Cash.Proof.mulR _ _ _ _ _ _ q21 q135 (@Cash.Proof.aj (Scale.R g) q7 q26 q345)
     have q445 := @Cash.Proof.aLeaf (Scale.R g) q7 q141 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q446 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q26 q51) q445 (@Cash.Proof.aj (Scale.R g) q7 q219 q260)
     let q447 := Cash.Proof.node q219 q260
     have q448 := Cash.Proof.mulR _ _ _ _ _ _ q442 (Cash.Proof.mulL _ _ _ _ _ _ q444 q443 q446) (@Cash.Proof.ajs (Scale.R g) q7 q438 q447)
     let q449 := Cash.Proof.node q287 q447
     have q450 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q287 q447) (@Cash.Proof.aj (Scale.R g) q7 q203 q449)
     have q451 := Cash.Proof.both _ _ _ _ _ _ _ q354 q28 (@Cash.Proof.aj (Scale.R g) q7 q288 q84)
     have q452 := @Cash.Proof.aLeaf (Scale.R g) q7 q114 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q453 := Cash.Proof.both _ _ _ _ _ _ _ q53 q452 (@Cash.Proof.aj (Scale.R g) q7 q54 q258)
     let q454 := Cash.Proof.node q288 q84
     let q455 := Cash.Proof.node q54 q258
     have q456 := Cash.Proof.both _ _ _ _ _ _ _ q451 q453 (@Cash.Proof.aj (Scale.R g) q7 q454 q455)
     have q457 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q203 q449) (Cash.Proof.node q454 q455)
     have q458 := Cash.Proof.mulL _ _ _ _ _ _ q440 q448 (Cash.Proof.both _ _ _ _ _ _ _ q450 q456 q457)
     have q459 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q194) rfl
     have q460 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q141) rfl
     have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q25) rfl
     have q462 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q25) q385
     let q463 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q25) q385
     have q464 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q461 q383 q462) q460 (@Cash.Proof.aj (Scale.R g) q7 q463 q345)
     let q465 := Cash.Proof.node q463 q345
     have q466 := Cash.Proof.mulL _ _ _ _ _ _ q459 q464 (@Cash.Proof.aj (Scale.R g) q7 q350 q465)
     have q467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q7 q23) rfl
     have q468 := @Cash.Proof.aj (Scale.R g) q7 q379 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23)
     let q469 := Cash.Proof.node q379 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23)
     let q470 := Cash.Proof.node q350 q465
     have q471 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q377 q467 q468) q466 (@Cash.Proof.aj (Scale.R g) q7 q469 q470)
     have q472 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q117) rfl
     have q473 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q27) rfl
     have q474 := Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@Cash.Proof.aj (Scale.R g) q7 q118 q200)
     have q475 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q114) rfl
     have q476 := Cash.Proof.mulL _ _ _ _ _ _ q391 q475 (@Cash.Proof.aj _ _ q44 _)
     have q477 := Cash.Proof.mulL _ _ _ _ _ _ q474 q476 (@Cash.Proof.aj (Scale.R g) q7 q346 q129)
     have q478 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q469 q470) q438
     have q479 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q458) (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q471 q477 q478)
     have q480 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q481 := @Cash.Proof.aLeaf (Scale.R g) q7 q23 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
     have q482 := Cash.Proof.both _ _ _ _ _ _ _ q480 q481 (@Cash.Proof.azl (Scale.R g) q7 q145)
     have q483 := @Cash.Proof.cLeaf (Scale.R g) q7 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q484 := @Cash.Proof.cLeaf (Scale.R g) q7 q25 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q485 := @Cash.Proof.cLeaf (Scale.R g) q7 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q486 := Cash.Proof.both _ _ _ _ _ _ _ q484 q485 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q487 := @Cash.Proof.aLeaf (Scale.R g) q7 q141 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q488 := Cash.Proof.both _ _ _ _ _ _ _ q486 q487 (@Cash.Proof.azl (Scale.R g) q7 q365)
     have q489 := @Cash.Proof.both (Scale.R g) _ q364 q417 q350 q465 Cash.Proof.z q365 q365 q483 q488 (@Cash.Proof.azl (Scale.R g) q7 q365)
     have q490 := Cash.Proof.both _ _ _ _ _ _ _ q482 q489 (@Cash.Proof.aj (Scale.R g) q7 q145 q365)
     have q491 := @Cash.Proof.aLeaf (Scale.R g) q7 q117 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q492 := @Cash.Proof.aLeaf (Scale.R g) q7 q27 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q493 := Cash.Proof.both _ _ _ _ _ _ _ q491 q492 (@Cash.Proof.aj (Scale.R g) q7 q130 q119)
     have q494 := @Cash.Proof.cLeaf (Scale.R g) q7 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q495 := @Cash.Proof.both (Scale.R g) _ q373 q115 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) Cash.Proof.z Cash.Proof.z Cash.Proof.z q494 q151 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q496 := Cash.Proof.both _ _ _ _ _ _ _ q493 q495 (@Cash.Proof.azr (Scale.R g) q7 q131)
     have q497 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q145 q365) q131
     have q504 := Cash.Proof.both _ _ _ _ _ _ _ q273 (@Cash.Proof.aj (Scale.R g) q7 q61 q35) (@Cash.Proof.azl (Scale.R g) q7 q212)
     have q514 := Cash.Proof.both _ _ _ _ _ _ _ q58 q337 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
     have q518 := fun (q1 : ¬q2 = q4) => have q168 := (Or.resolve_right (Or.imp q71 q82 (Cash.Proof.neCases _ _ _ q1)) q167 :); have q187 := (fun (q5 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q9 q11)) =>
       have q173 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q169 q5 q172) (Cash.Proof.mulL _ _ _ _ _ _ q45 q52 q56) :); have q179 := (Cash.Proof.heqMul _ _ _ q173 (Cash.Proof.mulL _ _ _ _ _ _ q177 q174 q178) :);
       have q185 := (Cash.Proof.hadd _ _ _ _ _ q168 q179 (Cash.Proof.both _ _ _ _ _ _ _ q183 q180 q184) :); have q186 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q185 q69 :); (Cash.Proof.hfalse q186 :) :); have q331 := (fun
       (q189 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q190 q90)) => have q243 := (Cash.Proof.hadd _ _ _ _ _ q189 q95 (@Cash.Proof.left1 _ _ q190 q90 q212 q35 _ (@Cash.Proof.right0 _ _ q61 q35 q90 _ q35
       (@Cash.Proof.cLeaf _ _ q60 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q35)) (@Cash.Proof.aj _ _ q190 q35)) :); have q250 := (fun (q242 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q190 q35)) =>
       have q249 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q242 q248) q243 q245 :); (Cash.Proof.hfalse q249 :) :); have q251 := (Or.resolve_right (Or.imp q238 q241 (And.right q85)) q250 :);
       have q252 := (Cash.Proof.heqMul _ _ _ q251 (@Cash.Proof.mulR _ _ q34 q35 q212 q116 _ _ q209 (@Cash.Proof.mulL _ _ q61 q35 q35 _ q51 _ q215 q49 (@Cash.Proof.ajs _ _ _ q51)) (@Cash.Proof.ajs _ _ q116 _)) :);
       have q272 := (Cash.Proof.hadd _ _ _ _ _ q189 q97 (@Cash.Proof.left0 _ _ q190 q90 _ q34 _ (@Cash.Proof.right1 _ _ q34 q62 q190 _ q34 q58 (@Cash.Proof.azr _ _ q34)) (@Cash.Proof.aj (Scale.R g) q7 q34 q90)) :); have q276 := (fun
       (q270 : Cash.Proof.Holds Cash.Proof.Kind.eq q271) => have q275 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q270 q272 q274 :); (Cash.Proof.hfalse q275 :) :); have q277 := (Or.resolve_left (Or.imp q266 q269 (And.right q96)) q276 :);
       have q280 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q277 q279) (@Cash.Proof.mulR _ _ q34 q35 _ _ _ _ (@Cash.Proof.mulL _ _ q34 q62 q34 q42 _ _ q38 q191 (@Cash.Proof.aj _ _ q42 _))
       (@Cash.Proof.mulL _ _ q34 q62 q35 q44 q130 _ q40 q198 (@Cash.Proof.ajs _ _ q44 q130)) (@Cash.Proof.aj _ _ _ _)) :); have q290 := (Cash.Proof.heqMul _ _ _ q280 (Cash.Proof.mulL _ _ _ _ _ _ q283 q285 q289) :);
       have q299 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q252 q263) q290 (Cash.Proof.both _ _ _ _ _ _ _ q292 q297 q298) :); have q316 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q168 q299
       (Cash.Proof.both _ _ _ _ _ _ _ q310 q314 q315) :); have q330 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q234) q316 q329 :); (Cash.Proof.hfalse q330 :) :); have q394 := (Cash.Proof.hmul _ _ _ _ _ q168
       (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q389 q392 q393) :); have q516 := (fun (q188 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q34 q35)) => have q500 := (fun
       (q333 : Cash.Proof.Holds Cash.Proof.Kind.eq q271) => have q340 := (fun (q334 : Cash.Proof.Holds Cash.Proof.Kind.eq q212) => have q339 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q334 q336)
       (@Cash.Proof.hadd _ _ _ _ q271 _ q212 q333 q188 (@Cash.Proof.both _ _ q9 q61 q34 q35 _ q212 q212 q273 (@Cash.Proof.aj (Scale.R g) q7 q61 q35) (@Cash.Proof.azl _ _ q212))) q338 :); (Cash.Proof.hfalse q339 :) :);
       have q341 := (Or.resolve_left (Or.imp q238 q241 (And.right q85)) q340 :); have q349 := (Cash.Proof.heqMul _ _ _ q341 (Cash.Proof.mulL _ _ _ _ _ _ q17 q344 q348) :); have q376 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heqMul _ _ _ q341 q359) q375 :); have q395 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q271 _ _ q333 (@Cash.Proof.mulL _ _ q9 q61 _ q34 q90 _ q278 q335 (@Cash.Proof.aj (Scale.R g) q7 q34 q90)))
       (@Cash.Proof.mulL _ _ q34 q90 _ _ _ _ q45 (@Cash.Proof.mulR _ _ q34 q35 q90 _ q345 _ q123 q135 (@Cash.Proof.ajs _ _ _ q345)) (@Cash.Proof.both _ _ q42 q44 q345 _ _ q129 _ (@Cash.Proof.aj _ _ q42 q345) (@Cash.Proof.aj _ _ q44 _)
       (@Cash.Proof.aj _ _ _ q129))) :); have q401 := (Cash.Proof.heqMul _ _ _ q395 (Cash.Proof.mulL _ _ _ _ _ _ q396 q398 q400) :); have q412 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q394 q401
       (Cash.Proof.both _ _ _ _ _ _ _ q407 q410 q411) :); have q428 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q376 q412 (Cash.Proof.both _ _ _ _ _ _ _ q423 q426 q427) :);
       have q498 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q428 q479 (Cash.Proof.both _ _ _ _ _ _ _ q490 q496 q497) :); have q499 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q349 q498
       (@Cash.Proof.both _ _ _ q346 _ q131 _ _ _ (@Cash.Proof.both _ _ q24 q345 q145 q365 _ _ _ q65 q142 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) (@Cash.Proof.both _ _ q118 q200 q130 q119 _ _ _ q148 (@Cash.Proof.cLeaf _ _ q27 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q499 :) :); have q513 := (fun (q332 : Cash.Proof.Holds Cash.Proof.Kind.ge
       (Cash.Proof.node q62 q61)) => have q511 := (fun (q501 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q9 q190)) => have q503 := (Cash.Proof.hadd _ _ _ _ _ q501 q332 (@Cash.Proof.right0 _ _ q62 q61 _ q9 q271
       (@Cash.Proof.left1 _ _ q9 q190 q62 _ q9 q58 (@Cash.Proof.azr _ _ q9)) (@Cash.Proof.aj _ _ q9 q61)) :); have q505 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q503 q188 q504 :); have q507 := (fun
       (q502 : Cash.Proof.Holds Cash.Proof.Kind.eq q212) => have q506 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q212 _ _ q502 q336) q505 q338 :); (Cash.Proof.hfalse q506 :) :); have q508 := (Or.resolve_left
       (Or.imp q238 q241 (And.right q85)) q507 :); have q509 := (Cash.Proof.hadd _ _ _ _ _ q501 q188 (@Cash.Proof.right0 _ _ q34 q35 _ q190 _ (@Cash.Proof.left0 _ _ q9 q190 q34 _ q190 q273 (@Cash.Proof.azl _ _ q190))
       (@Cash.Proof.aj _ _ q190 q35)) :); have q510 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q508 q248) q509 q245 :); (Cash.Proof.hfalse q510 :) :); (Or.elim (Or.imp q266 q269 (And.right q96)) q500 q511 :) :);
       (Or.elim (Cash.Proof.branchStrong _ _ q514) q331 q513 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                                                       (@Cash.Proof.azl _ _ _))) q187 q516 :)
     exact Classical.byContradiction q518)
  rw [e,show X.d₁ Y = (X ⊔ Y).tr - (X ⊓ Y).tr by (suffices q0 : ∀ (x y : Scale.R g), |x - y| = max x y - min x y from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                     have q3 := Joint.stat_sub _ (Joint.stat_tr _ (Joint.rep_sup _ q1 q2)) (Joint.stat_tr _ (Joint.rep_inf _ q1 q2))
                                                     have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                     exact Joint.stat_eq _ (Joint.stat_d₁ _ q1 q2) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2
                                                            let q2 := qi1 - qi2
                                                            let q3 := |q2|
                                                            let q4 := max qi1 qi2 - min qi1 qi2
                                                            have q6 := @Scale.instIsStrictOrderedRingR g
                                                            let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                            have q8 := @Cash.Proof.normAtom (Scale.R g) q7 (max qi1 qi2)
                                                            have q9 := @Cash.Proof.normAtom (Scale.R g) q7 (min qi1 qi2)
                                                            let q10 := Cash.Proof.pre (min qi1 qi2) 1 Cash.Proof.eps
                                                            have q11 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            let q12 := Cash.Proof.pre (max qi1 qi2) 1 Cash.Proof.eps
                                                            let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                            have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q13
                                                            have q15 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q9 q11) q14
                                                            let q16 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                            have q17 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q17
                                                            let q19 := Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                            let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                            have q21 := @Cash.Proof.normSub _ q7 _ _ _ _ _ q15 q18 (@Cash.Proof.aj (Scale.R g) q7 q19 q20)
                                                            have q22 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q21 q5
                                                            have q24 := @Cash.Proof.cLeaf (Scale.R g) q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q25 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q26 := Cash.Proof.both _ _ _ _ _ _ _ q24 q25 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                            let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                            let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                            let q30 := Cash.Proof.node q28 q29
                                                            have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (Cash.Proof.normNeg _ _ _ q15 q26) (@Cash.Proof.ajs (Scale.R g) q7 q27 q30)
                                                            have q32 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q31 q23
                                                            have q36 := fun (q34 : max qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 _ _ q29 _ (@Cash.Proof.normAtom _ _ qi1)
                                                              (@Cash.Proof.normNeg _ _ _ _ q29 q8 q25) (@Cash.Proof.aj _ _ _ q29)) q34
                                                            have q39 := fun (q37 : max qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 _ _ q29 _ (@Cash.Proof.normAtom _ _ qi2)
                                                              (@Cash.Proof.normNeg _ _ _ _ q29 q8 q25) (@Cash.Proof.ajs _ _ _ q29)) q37
                                                            have q40 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 qi1 qi2)
                                                            let q42 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                            let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                                                            have q46 := fun (q44 : min qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 _ q43 q13 _ (@Cash.Proof.normAtom _ _ qi1)
                                                              (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.ajs _ _ q43 q13)) q44
                                                            have q49 := fun (q47 : min qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 _ _ q13 _ (@Cash.Proof.normAtom _ _ qi2)
                                                              (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.ajs _ _ _ q13)) q47
                                                            have q50 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 qi1 qi2)
                                                            have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q10) rfl
                                                            have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q42) rfl
                                                            have q54 := @Cash.Proof.aj (Scale.R g) q7 q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                                                            have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q56 (@Cash.Proof.azr (Scale.R g) q7 q27)
                                                            have q58 := And.left (@Cash.Rules.abs_rule (Scale.R g) q7 q2)
                                                            have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q58
                                                            have q60 := Cash.Proof.right1 _ _ _ _ _ q17 (@Cash.Proof.azr (Scale.R g) q7 q19)
                                                            have q62 := @Cash.Proof.cLeaf (Scale.R g) q7 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q63 := Cash.Proof.both _ _ _ _ _ _ _ q11 q62 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            let q67 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                            have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q67) rfl
                                                            let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                                            have q70 := Cash.Proof.mulL _ _ _ _ _ _ q52 q68 (@Cash.Proof.aj (Scale.R g) q7 q28 q69)
                                                            have q71 := @Cash.Proof.cLeaf (Scale.R g) q7 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q72 := @Cash.Proof.cLeaf (Scale.R g) q7 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q43 q69 _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ qi2 _ q69 (@Cash.Proof.normAtom _ _ qi2)
                                                              (@Cash.Proof.cLeaf _ _ q67 _ _ rfl)) (@Cash.Proof.aj _ _ q43 q69)) q73
                                                            have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q74 (@Cash.Proof.right1 _ _ _ _ q27 _ _ (@Cash.Proof.ajs _ _ q27 _) (@Cash.Proof.aj _ _ _ _))
                                                            have q76 := And.right (@Cash.Rules.abs_rule (Scale.R g) q7 q2)
                                                            have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 (And.left q76)
                                                            have q80 := Cash.Proof.both _ _ _ _ _ _ _ q11 q72 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                                            have q85 := @Cash.Proof.cLeaf (Scale.R g) q7 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q86 := Cash.Proof.both _ _ _ _ _ _ _ q62 q85 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q87 := @Cash.Proof.aj (Scale.R g) q7 q43 (Cash.Proof.node q69 q27)
                                                            have q88 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q7 q27 q69) q87
                                                            have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (Cash.Proof.normNeg _ _ _ q74 q86) q88
                                                            have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 (And.left (And.right q76))
                                                            have q102 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q19 q20)) => have q82 := (fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q43 q29)) =>
                                                              have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q59 q33 q60) q41 (@Cash.Proof.left1 _ _ q13 _ _ q43 _
                                                              (@Cash.Proof.right1 _ _ q43 q29 _ _ q43 q25 (@Cash.Proof.azr _ _ q43)) (@Cash.Proof.aj _ _ q13 q43)) :); have q65 := (fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                              (Cash.Proof.node q13 q43)) => have q55 := (Cash.Proof.heqMul _ _ _ q51 (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54) :);
                                                              have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q61 q63 :); (Cash.Proof.hfalse q64 :) :); have q66 := (Or.resolve_left (Or.imp q46 q49 (And.right q50)) q65 :);
                                                              have q78 := (Cash.Proof.hadd _ _ _ _ _ q77 q41 (@Cash.Proof.left0 _ _ _ _ _ q29 _ (@Cash.Proof.right0 _ _ q43 q29 _ _ q29 q62 (@Cash.Proof.azl _ _ q29))
                                                              (@Cash.Proof.aj _ _ q29 _)) :); have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33 q78 (@Cash.Proof.both _ _ q19 q20 q29 _ q13 _ _
                                                              (@Cash.Proof.left1 _ _ q13 _ q29 _ q13 q25 (@Cash.Proof.azr _ _ q13)) (@Cash.Proof.right1 _ _ _ q27 q20 _ _ (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.azr _ _ _))
                                                              (@Cash.Proof.aj _ _ q13 _)) :); have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q66 q70) q79 q80 :); (Cash.Proof.hfalse q81 :) :);
                                                              have q100 := (fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q29 q84)) => have q92 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
                                                              (Cash.Proof.hadd _ _ _ _ _ q59 q33 q60) q83 (@Cash.Proof.right0 _ _ q29 q84 q19 q13 _ (@Cash.Proof.left1 _ _ q13 _ q29 _ q13 q25 (@Cash.Proof.azr _ _ q13))
                                                              (@Cash.Proof.aj _ _ q13 q84)) :); have q94 := (fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q13 q84)) =>
                                                              have q93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ q91 q70) q92 q80 :); (Cash.Proof.hfalse q93 :) :); have q95 := (Or.resolve_right
                                                              (Or.imp q46 q49 (And.right q50)) q94 :); have q96 := (Cash.Proof.heqMul _ _ _ q95 (Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54) :); have q97 := (Cash.Proof.hadd _ _ _ _ _ q96 q33
                                                              (@Cash.Proof.right0 _ _ q19 q20 _ _ _ (@Cash.Proof.both _ _ q28 _ q13 _ _ _ _ q11 (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ q20)) :);
                                                              have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q97 q83 (@Cash.Proof.both _ _ _ q20 q29 q84 _ _ _ (@Cash.Proof.left1 _ _ _ _ q29 _ _ q25 (@Cash.Proof.azr _ _ _))
                                                              (@Cash.Proof.ajs _ _ q20 q84) (@Cash.Proof.aj _ _ _ _)) :); have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q90 q98 (@Cash.Proof.both _ _ q43 _ _ _ _ _ _ q71
                                                              (@Cash.Proof.both _ _ q69 q27 q84 q20 _ _ _ q72 q17 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :);
                                                              (Cash.Proof.hfalse q99 :) :); (Or.elim (Or.imp q36 q39 (And.right q40)) q82 q100 :)
                                                            have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q43 q69 _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ qi2 q84 q69
                                                              (@Cash.Proof.normAtom _ _ qi2) q85) (@Cash.Proof.aj _ _ q43 q69)) q18 (@Cash.Proof.left1 _ _ q43 q69 q20 _ _ (@Cash.Proof.aj _ _ q69 q20) (@Cash.Proof.aj _ _ q43 _))
                                                            have q107 := fun (q104 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q105 q104
                                                            have q110 := fun (q108 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q20 _ q74 q18 (@Cash.Proof.left1 _ _ _ q84 q20 _ _
                                                              (@Cash.Proof.aj _ _ q84 q20) (@Cash.Proof.aj _ _ _ _))) q108
                                                            have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ qi2 _ q84 q13 _ (@Cash.Proof.normAtom _ _ qi2) (Cash.Proof.normNeg _ _ _ q9 q11)
                                                              (@Cash.Proof.ajs _ _ q84 q13)) (And.left q50)
                                                            have q114 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 qi1 qi2)
                                                            have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ q8 (@Cash.Proof.normNeg _ _ qi1 q43 _ (@Cash.Proof.normAtom _ _ qi1) q71)
                                                              (@Cash.Proof.ajs _ _ _ _)) q114
                                                            have q116 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q117 := Cash.Proof.both _ _ _ _ _ _ _ q71 q116 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q118 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.azr (Scale.R g) q7 q28)
                                                            have q119 := Cash.Proof.left0 _ _ _ _ _ q118 (@Cash.Proof.aj (Scale.R g) q7 q28 q69)
                                                            have q121 := Cash.Proof.both _ _ _ _ _ _ _ q24 q85 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q125 := And.left (@Cash.Rules.min_rule (Scale.R g) q7 qi1 qi2)
                                                            have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ qi1 _ q43 q13 _ (@Cash.Proof.normAtom _ _ qi1) (Cash.Proof.normNeg _ _ _ q9 q11)
                                                              (@Cash.Proof.ajs _ _ q43 q13)) q125
                                                            have q127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ q69 _ q8 (@Cash.Proof.normNeg _ _ qi2 q84 q69 (@Cash.Proof.normAtom _ _ qi2) q85)
                                                              (@Cash.Proof.aj _ _ _ q69)) (And.left q40)
                                                            have q129 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q28 _ _ _ _ (@Cash.Proof.right1 _ _ _ q29 _ _ _ q25 (@Cash.Proof.azr _ _ _)) q54) q72 (@Cash.Proof.azr _ _ _)
                                                            have q131 := Cash.Proof.both _ _ _ _ _ _ _ q24 q71 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                            have q135 := fun (q103 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q30 q27)) => have q123 := (fun (q111 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q43
                                                              (Cash.Proof.node q69 q20))) => have q113 := (Cash.Proof.hadd _ _ _ _ _ q111 q103 (@Cash.Proof.both _ _ q43 _ q30 q27 _ q69 _ (@Cash.Proof.right1 _ _ q28 q29 q43 _ _
                                                              (@Cash.Proof.aj _ _ q43 q29) (@Cash.Proof.aj _ _ q28 _)) (@Cash.Proof.left1 _ _ q69 q20 q27 _ q69 (@Cash.Proof.cLeaf _ _ q16 _ _ rfl) (@Cash.Proof.azr _ _ q69))
                                                              (@Cash.Proof.aj _ _ _ q69)) :); have q120 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q113 q115 q119 :);
                                                              have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q112 q120 q121 :); (Cash.Proof.hfalse q122 :) :); have q133 := (fun (q124 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                              (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) (Cash.Proof.node q84 q20))) => have q128 := (Cash.Proof.hadd _ _ _ _ _ q124 q103 (@Cash.Proof.both _ _ _ _ q30 q27 _ q84 _
                                                              (@Cash.Proof.right1 _ _ q28 q29 _ _ _ (@Cash.Proof.aj _ _ _ q29) (@Cash.Proof.aj _ _ q28 _)) (@Cash.Proof.left1 _ _ q84 q20 q27 _ q84 (@Cash.Proof.cLeaf _ _ q16 _ _ rfl)
                                                              (@Cash.Proof.azr _ _ q84)) (@Cash.Proof.aj _ _ _ q84)) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q127 q128 q129 :);
                                                              have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q126 q130 q131 :); (Cash.Proof.hfalse q132 :) :); (Or.elim (Or.imp q107 q110 (And.right (And.right q76))) q123 q133 :)
                                                            have q137 := fun (q1 : ¬q3 = q4) => Or.elim (Or.imp q22 q32 (Cash.Proof.neCases _ _ _ q1)) q102 q135
                                                            exact Classical.byContradiction q137)]
  exact (le_abs_self _).trans (abs_tr_sub ..)

theorem abs_tr_sub_le_d₁ : |X.tr - Y.tr| ≤ X.d₁ Y :=
  abs_le.mpr ⟨by (suffices q0 : ∀ (x y : Scale.R g), -|x - y| ≤ x - y from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                     have q3 := Joint.stat_sub _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
                     have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                     exact Joint.stat_le _ (Joint.stat_neg _ (Joint.stat_d₁ _ q1 q2)) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                           (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2
                            have q2 := @Scale.instIsStrictOrderedRingR g
                            let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                            have q4 := @Cash.Proof.normAtom (Scale.R g) q3 (|qi1 - qi2|)
                            have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                            have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ qi2 _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                              (@Cash.Proof.ajs _ _ _ _)) q7
                            have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                            have q12 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q8 q11) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                            have q13 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 (qi1 - qi2))
                            have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (And.right q13))
                            have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q16 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                            have q17 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)))
                              (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                            have q18 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q4 q15) q8 (Cash.Proof.right0 _ _ _ _ _ q16 q17)
                            have q21 := fun (q1 : ¬-|qi1 - qi2| ≤ qi1 - qi2) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q14 q19
                              (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q15 q5 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) q6 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q20 :)
                            exact Classical.byContradiction q21), by (suffices q0 : ∀ (x y : Scale.R g), x - y ≤ |x - y| from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                         have q3 := Joint.stat_sub _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
                                                                         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                                         exact Joint.stat_le _ q3 (Joint.stat_d₁ _ q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1 qi2
                                                                      have q2 := @Scale.instIsStrictOrderedRingR g
                                                                      let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                      have q4 := @Cash.Proof.normAtom (Scale.R g) q3 (|qi1 - qi2|)
                                                                      have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ qi2 _ _ (@Cash.Proof.normAtom _ _ qi2)
                                                                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ _ _)) q7
                                                                      have q9 := Cash.Proof.normSub _ _ _ _ _ q4 q8 (@Cash.Proof.ajs _ _ _ _)
                                                                      have q10 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 (qi1 - qi2))
                                                                      have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (And.left q10)
                                                                      have q12 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q12
                                                                      have q14 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                        (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                      have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q13 q14
                                                                      have q16 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q17 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                        (Cash.Proof.pre qi1 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps))
                                                                      have q18 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q4 q16) q17
                                                                      have q21 := fun (q1 : ¬qi1 - qi2 ≤ |qi1 - qi2|) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                                                        have q20 := (Cash.Proof.hadd _ _ _ _ _ q11 q19 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q12 (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                                                        (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) q16 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q20 :)
                                                                      exact Classical.byContradiction q21)⟩

theorem owe_lipschitz_one_side (a : g.R) :
    X.owe Y a ≤ Z.owe W a + (X.owe Z 0 + W.owe Y 0) := by
  have h := X.owe_triangle Z Y 0 a
  have k := Z.owe_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z W a)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe W Y 0)) (@Cash.Proof.ajs _ _ _ _)
   let q5 := Cash.Proof.pre (owe Z Y a) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z Y a)) q6
   let q8 := Cash.Proof.pre (owe Z W a) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @Cash.Proof.aj (Scale.R g) q3 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   let q11 := Cash.Proof.pre (owe W Y 0) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q13 := @Cash.Proof.aj (Scale.R g) q3 q12 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
   have q14 := Cash.Proof.normSub _ _ _ _ _ q4 q7 (Cash.Proof.left1 _ _ _ _ _ q10 q13)
   have q15 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q14 k
   have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe W Y 0)) (@Cash.Proof.ajs _ _ _ q12)
   let q17 := Cash.Proof.pre (owe X Z 0) 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q19 := @Cash.Proof.ajs (Scale.R g) q3 q9 (Cash.Proof.node q12 q18)
   have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z W a)) q16 q19
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q21 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) (Cash.Proof.normNeg _ _ _ q20 q25) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (owe Z Y a)) (@Cash.Proof.aj _ _ q18 _)
   let q29 := Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf (Scale.R g) q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) q30
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q33 := @Cash.Proof.ajs (Scale.R g) q3 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q34 := @Cash.Proof.aj (Scale.R g) q3 q18 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q32)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q28 q31 (Cash.Proof.left1 _ _ _ _ _ q33 q34)
   have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 h
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q3 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q39 := Cash.Proof.left1 _ _ _ _ _ q37 (@Cash.Proof.azr (Scale.R g) q3 q38)
   have q40 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) Cash.Proof.z q32 q30 (@Cash.Proof.azl (Scale.R g) q3 q32)
   have q41 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q32
   have q42 := @Cash.Proof.aj (Scale.R g) q3 q38 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q32)
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 (Cash.Proof.left1 _ _ _ _ _ q40 q41) q42
   have q45 := fun (q1 : ¬owe X Y a ≤ owe Z W a + (owe X Z 0 + owe W Y 0)) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (@Cash.Proof.negLE _ _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15
     (Cash.Proof.hadd _ _ _ _ _ q27 q36 q43) (@Cash.Proof.both _ _ q12 _ q38 _ _ _ _ q22 (@Cash.Proof.both _ _ q9 _ _ q32 _ _ _ q21 (@Cash.Proof.cLeaf _ _ q5 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

theorem abs_owe_sub (a : g.R) :
    |X.owe Y a - Z.owe W a| ≤ X.d₁ Z + Y.d₁ W := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := owe X Y a - owe Z W a
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (owe Z W a) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe Z W a)) q8
   let q10 := Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Y a)) q9 (@Cash.Proof.aj (Scale.R g) q6 q11 q12)
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q15
   let q17 := Cash.Proof.node q11 q12
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q19 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.ajs (Scale.R g) q6 q17 q18)
   have q21 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q4
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q25) q16 (@Cash.Proof.ajs (Scale.R g) q6 q26 q18)
   have q29 := fun (q22 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q22
   have q30 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q2)
   let q32 := Cash.Proof.pre (owe W Y 0) 1 Cash.Proof.eps
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe W Y 0)) q33
   let q35 := Cash.Proof.pre (d₁ W Y) 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q37 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q36
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ W Y)) q34 q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (@owe_le_d₁ g A V W Y)
   let q40 := Cash.Proof.pre (owe X Z 0) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf (Scale.R g) q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Z 0)) q41
   let q43 := Cash.Proof.pre (d₁ X Z) 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := @Cash.Proof.ajs (Scale.R g) q6 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ X Z)) q42 q45
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (@owe_le_d₁ g A V X Z)
   let q48 := Cash.Proof.pre (d₁ Y W) 1 Cash.Proof.eps
   have q49 := @Cash.Proof.cLeaf (Scale.R g) q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ q44 _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ X Z)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ q44 _)) q51
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q54 := @Cash.Proof.aj (Scale.R g) q6 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q56 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)) q55
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q52 (Cash.Proof.right0 _ _ _ _ _ q54 q56)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ W Y)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q49) (@Cash.Proof.ajs _ _ _ _))
     (@d₁_comm g A V Y W)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q48) rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q35) rfl
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q65 := @Cash.Proof.aj (Scale.R g) q6 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q66 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q65)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe Z W a)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Z 0)) (@Cash.Proof.normAtom
     (Scale.R g) q6 (owe W Y 0)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.normNeg _ _ _ q11 _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Y a)) q23)
     (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ q26 _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q26)) (@Cash.Proof.aj _ _ _ _))
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (@owe_lipschitz_one_side g A V X Y Z W a)
   have q69 := Cash.Proof.hadd _ _ _ _ _ q66 q68 (@Cash.Proof.both _ _ q64 _ _ _ _ _ _ (@Cash.Proof.ajs _ _ q64 _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q70 := @Cash.Proof.cLeaf (Scale.R g) q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q73 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.azr (Scale.R g) q6 q53)
   have q74 := @Cash.Proof.cLeaf (Scale.R g) q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q26 q36 Cash.Proof.z q26 q75 (@Cash.Proof.azl (Scale.R g) q6 q26)
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q74 q76 (@Cash.Proof.azl (Scale.R g) q6 q26)
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q73 q77 (@Cash.Proof.aj (Scale.R g) q6 q53 q26)
   have q80 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q80 q25 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q85 := Cash.Proof.pre (owe Z X 0) 1 Cash.Proof.eps
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe Z X 0)) q86
   let q88 := Cash.Proof.pre (d₁ Z X) 1 Cash.Proof.eps
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q90 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) q89
   have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ Z X)) q87 q90
   have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 (@owe_le_d₁ g A V Z X)
   have q94 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe Z X 0)) (@Cash.Proof.normAtom (Scale.R g) q6 (owe Y W 0)) (@Cash.Proof.aj _ _ _ _)
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q96 := Cash.Proof.pre (owe Y W 0) 1 Cash.Proof.eps
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   let q98 := Cash.Proof.node q95 q97
   have q99 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe X Y a)) q94 (@Cash.Proof.ajs (Scale.R g) q6 q11 q98)
   have q100 := @Cash.Proof.left1 (Scale.R g) _ q98 q11 q12 q17 (Cash.Proof.node q98 q17) (@Cash.Proof.aj (Scale.R g) q6 q11 q12) (@Cash.Proof.aj (Scale.R g) q6 q98 q17)
   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q99 q9 q100) (@owe_lipschitz_one_side g A V Z W X Y a)
   have q102 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q55 _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ Z X)) (@Cash.Proof.normNeg _ _ _ q44 q55 (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ X Z)) q50)
     (@Cash.Proof.aj _ _ _ q55)) (@d₁_comm g A V X Z)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q88) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q43) rfl
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q106 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj (Scale.R g) q6 q105 q44)
   have q107 := Cash.Proof.hadd _ _ _ _ _ q101 (Cash.Proof.heqMul _ _ _ q102 q106) (@Cash.Proof.right1 _ _ q105 q44 _ _ _ (@Cash.Proof.left1 _ _ q98 q17 q44 _ _ (@Cash.Proof.ajs _ _ q17 q44) (@Cash.Proof.aj _ _ q98 _))
     (@Cash.Proof.aj _ _ q105 _))
   have q108 := @Cash.Proof.cLeaf (Scale.R g) q6 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (owe Y W 0)) q108
   let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d₁ Y W)) q109 (@Cash.Proof.aj (Scale.R g) q6 q64 q110)
   have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 (@owe_le_d₁ g A V Y W)
   have q113 := @Cash.Proof.left1 (Scale.R g) _ q95 q97 q110 Cash.Proof.z q95 q108 (@Cash.Proof.azr (Scale.R g) q6 q95)
   let q114 := Cash.Proof.node q44 q17
   have q115 := Cash.Proof.left0 _ _ _ _ _ q113 (@Cash.Proof.aj (Scale.R g) q6 q95 q114)
   have q116 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q105 q64) (Cash.Proof.node q95 q114)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q105 q64) q115 q116
   have q118 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q107 q112 q117
   have q119 := @Cash.Proof.cLeaf (Scale.R g) q6 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.right0 (Scale.R g) _ q44 q17 q55 Cash.Proof.z q17 q120 (@Cash.Proof.azl (Scale.R g) q6 q17)
   have q122 := @Cash.Proof.both (Scale.R g) _ q89 q55 q95 q114 Cash.Proof.z q17 q17 q119 q121 (@Cash.Proof.azl (Scale.R g) q6 q17)
   have q123 := @Cash.Proof.cLeaf (Scale.R g) q6 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q123 q71 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q125 := Cash.Proof.left1 _ _ _ _ _ q124 (@Cash.Proof.azr (Scale.R g) q6 q53)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q122 (@Cash.Proof.aj (Scale.R g) q6 q53 q17)
   have q128 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q8 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q80 q129 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q132 := fun (q1 : ¬q3 ≤ d₁ X Z + d₁ Y W) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ _ _ _ _ q47 q58 (@Cash.Proof.both _ _ _ q44 _ q55 _ _ _
     (@Cash.Proof.right1 _ _ q53 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q53 _)) q50 (@Cash.Proof.azr _ _ _)) :); have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q59 (@Cash.Proof.ajs _ _ _ _) :);
     have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q69 q78 :); have q83 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q18 q17)) =>
     have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q79 q81 :); (Cash.Proof.hfalse q82 :) :); have q84 := (Or.resolve_left (Or.imp q21 q29 (And.right (And.right q30))) q83 :); have q93 := (Cash.Proof.hadd _ _ _ _ _ q92 q58
     (@Cash.Proof.both _ _ _ q89 _ q55 _ _ _ (@Cash.Proof.right1 _ _ q53 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q53 _)) (@Cash.Proof.aj _ _ q89 q55) (@Cash.Proof.aj _ _ _ _)) :);
     have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q93 q118 q126 :); have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q127 q130 :); (Cash.Proof.hfalse q131 :)
   exact Classical.byContradiction q132)

theorem tail_lipschitz_one_side (a : g.R) :
    X.tail Y a ≤ Z.tail W a + (X.tail Z 0 + W.tail Y 0) := by
  have h := X.tail_triangle Z Y 0 a
  have k := Z.tail_triangle W Y a 0
  simp only [add_zero,zero_add] at h k
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail Z W a)) (@Cash.Proof.normAtom (Scale.R g) q3 (tail W Y 0)) (@Cash.Proof.ajs _ _ _ _)
   let q5 := Cash.Proof.pre (tail Z Y a) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail Z Y a)) q6
   let q8 := Cash.Proof.pre (tail Z W a) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @Cash.Proof.aj (Scale.R g) q3 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   let q11 := Cash.Proof.pre (tail W Y 0) 1 Cash.Proof.eps
   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q13 := @Cash.Proof.aj (Scale.R g) q3 q12 (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
   have q14 := Cash.Proof.normSub _ _ _ _ _ q4 q7 (Cash.Proof.left1 _ _ _ _ _ q10 q13)
   have q15 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q14 k
   have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (tail W Y 0)) (@Cash.Proof.ajs _ _ _ q12)
   let q17 := Cash.Proof.pre (tail X Z 0) 1 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q19 := @Cash.Proof.ajs (Scale.R g) q3 q9 (Cash.Proof.node q12 q18)
   have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail Z W a)) q16 q19
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q21 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail X Y a)) (Cash.Proof.normNeg _ _ _ q20 q25) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail X Z 0)) (@Cash.Proof.normAtom (Scale.R g) q3 (tail Z Y a)) (@Cash.Proof.aj _ _ q18 _)
   let q29 := Cash.Proof.pre (tail X Y a) 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf (Scale.R g) q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (tail X Y a)) q30
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q33 := @Cash.Proof.ajs (Scale.R g) q3 q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q34 := @Cash.Proof.aj (Scale.R g) q3 q18 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q32)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q28 q31 (Cash.Proof.left1 _ _ _ _ _ q33 q34)
   have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 h
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q3 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q39 := Cash.Proof.left1 _ _ _ _ _ q37 (@Cash.Proof.azr (Scale.R g) q3 q38)
   have q40 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) Cash.Proof.z q32 q30 (@Cash.Proof.azl (Scale.R g) q3 q32)
   have q41 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q32
   have q42 := @Cash.Proof.aj (Scale.R g) q3 q38 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q32)
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q39 (Cash.Proof.left1 _ _ _ _ _ q40 q41) q42
   have q45 := fun (q1 : ¬tail X Y a ≤ tail Z W a + (tail X Z 0 + tail W Y 0)) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (@Cash.Proof.negLE _ _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15
     (Cash.Proof.hadd _ _ _ _ _ q27 q36 q43) (@Cash.Proof.both _ _ q12 _ q38 _ _ _ _ q22 (@Cash.Proof.both _ _ q9 _ _ q32 _ _ _ q21 (@Cash.Proof.cLeaf _ _ q5 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

theorem abs_tail_sub (a : g.R) :
    |X.tail Y a - Z.tail W a| ≤ X.d Z + Y.d W := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tail X Y a - tail Z W a
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (tail Z W a) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail Z W a)) q8
   let q10 := Cash.Proof.pre (tail X Y a) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail X Y a)) q9 (@Cash.Proof.aj (Scale.R g) q6 q11 q12)
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q15
   let q17 := Cash.Proof.node q11 q12
   let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q19 := Cash.Proof.normSub _ _ _ _ _ q13 q16 (@Cash.Proof.ajs (Scale.R g) q6 q17 q18)
   have q21 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q4
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q25) q16 (@Cash.Proof.ajs (Scale.R g) q6 q26 q18)
   have q29 := fun (q22 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q22
   have q30 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q2)
   let q32 := Cash.Proof.pre (tail W Y 0) 1 Cash.Proof.eps
   have q33 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail W Y 0)) q33
   let q35 := Cash.Proof.pre (d W Y) 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q37 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q36
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d W Y)) q34 q37
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (@tail_le_d g A V W Y)
   let q40 := Cash.Proof.pre (tail X Z 0) 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf (Scale.R g) q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail X Z 0)) q41
   let q43 := Cash.Proof.pre (d X Z) 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := @Cash.Proof.ajs (Scale.R g) q6 q44 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) q42 q45
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (@tail_le_d g A V X Z)
   let q48 := Cash.Proof.pre (d Y W) 1 Cash.Proof.eps
   have q49 := @Cash.Proof.cLeaf (Scale.R g) q6 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ q44 _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ q44 _)) q51
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q54 := @Cash.Proof.aj (Scale.R g) q6 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q56 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48)) q55
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q52 (Cash.Proof.right0 _ _ _ _ _ q54 q56)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d W Y)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q49) (@Cash.Proof.ajs _ _ _ _))
     (@d_comm g A V Y W)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q48) rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q35) rfl
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q65 := @Cash.Proof.aj (Scale.R g) q6 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
   have q66 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q62 q63 q65)
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail Z W a)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail X Z 0)) (@Cash.Proof.normAtom
     (Scale.R g) q6 (tail W Y 0)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.normNeg _ _ _ q11 _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail X Y a)) q23)
     (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ q26 _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q26)) (@Cash.Proof.aj _ _ _ _))
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (@tail_lipschitz_one_side g A V X Y Z W a)
   have q69 := Cash.Proof.hadd _ _ _ _ _ q66 q68 (@Cash.Proof.both _ _ q64 _ _ _ _ _ _ (@Cash.Proof.ajs _ _ q64 _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q70 := @Cash.Proof.cLeaf (Scale.R g) q6 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q6 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q73 := Cash.Proof.left1 _ _ _ _ _ q72 (@Cash.Proof.azr (Scale.R g) q6 q53)
   have q74 := @Cash.Proof.cLeaf (Scale.R g) q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := @Cash.Proof.right0 (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q26 q36 Cash.Proof.z q26 q75 (@Cash.Proof.azl (Scale.R g) q6 q26)
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q74 q76 (@Cash.Proof.azl (Scale.R g) q6 q26)
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q73 q77 (@Cash.Proof.aj (Scale.R g) q6 q53 q26)
   have q80 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q80 q25 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q85 := Cash.Proof.pre (tail Z X 0) 1 Cash.Proof.eps
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail Z X 0)) q86
   let q88 := Cash.Proof.pre (d Z X) 1 Cash.Proof.eps
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q90 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) q89
   have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Z X)) q87 q90
   have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 (@tail_le_d g A V Z X)
   have q94 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail Z X 0)) (@Cash.Proof.normAtom (Scale.R g) q6 (tail Y W 0)) (@Cash.Proof.aj _ _ _ _)
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q96 := Cash.Proof.pre (tail Y W 0) 1 Cash.Proof.eps
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   let q98 := Cash.Proof.node q95 q97
   have q99 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail X Y a)) q94 (@Cash.Proof.ajs (Scale.R g) q6 q11 q98)
   have q100 := @Cash.Proof.left1 (Scale.R g) _ q98 q11 q12 q17 (Cash.Proof.node q98 q17) (@Cash.Proof.aj (Scale.R g) q6 q11 q12) (@Cash.Proof.aj (Scale.R g) q6 q98 q17)
   have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q99 q9 q100) (@tail_lipschitz_one_side g A V Z W X Y a)
   have q102 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q55 _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Z X)) (@Cash.Proof.normNeg _ _ _ q44 q55 (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) q50)
     (@Cash.Proof.aj _ _ _ q55)) (@d_comm g A V X Z)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q88) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q43) rfl
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q106 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj (Scale.R g) q6 q105 q44)
   have q107 := Cash.Proof.hadd _ _ _ _ _ q101 (Cash.Proof.heqMul _ _ _ q102 q106) (@Cash.Proof.right1 _ _ q105 q44 _ _ _ (@Cash.Proof.left1 _ _ q98 q17 q44 _ _ (@Cash.Proof.ajs _ _ q17 q44) (@Cash.Proof.aj _ _ q98 _))
     (@Cash.Proof.aj _ _ q105 _))
   have q108 := @Cash.Proof.cLeaf (Scale.R g) q6 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (tail Y W 0)) q108
   let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q96
   have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y W)) q109 (@Cash.Proof.aj (Scale.R g) q6 q64 q110)
   have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 (@tail_le_d g A V Y W)
   have q113 := @Cash.Proof.left1 (Scale.R g) _ q95 q97 q110 Cash.Proof.z q95 q108 (@Cash.Proof.azr (Scale.R g) q6 q95)
   let q114 := Cash.Proof.node q44 q17
   have q115 := Cash.Proof.left0 _ _ _ _ _ q113 (@Cash.Proof.aj (Scale.R g) q6 q95 q114)
   have q116 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q105 q64) (Cash.Proof.node q95 q114)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q105 q64) q115 q116
   have q118 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q107 q112 q117
   have q119 := @Cash.Proof.cLeaf (Scale.R g) q6 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.right0 (Scale.R g) _ q44 q17 q55 Cash.Proof.z q17 q120 (@Cash.Proof.azl (Scale.R g) q6 q17)
   have q122 := @Cash.Proof.both (Scale.R g) _ q89 q55 q95 q114 Cash.Proof.z q17 q17 q119 q121 (@Cash.Proof.azl (Scale.R g) q6 q17)
   have q123 := @Cash.Proof.cLeaf (Scale.R g) q6 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q123 q71 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q125 := Cash.Proof.left1 _ _ _ _ _ q124 (@Cash.Proof.azr (Scale.R g) q6 q53)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q125 q122 (@Cash.Proof.aj (Scale.R g) q6 q53 q17)
   have q128 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q8 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q80 q129 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q132 := fun (q1 : ¬q3 ≤ d X Z + d Y W) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :); have q59 := (Cash.Proof.hadd _ _ _ _ _ q47 q58 (@Cash.Proof.both _ _ _ q44 _ q55 _ _ _
     (@Cash.Proof.right1 _ _ q53 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q53 _)) q50 (@Cash.Proof.azr _ _ _)) :); have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q59 (@Cash.Proof.ajs _ _ _ _) :);
     have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q69 q78 :); have q83 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q18 q17)) =>
     have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q31 q79 q81 :); (Cash.Proof.hfalse q82 :) :); have q84 := (Or.resolve_left (Or.imp q21 q29 (And.right (And.right q30))) q83 :); have q93 := (Cash.Proof.hadd _ _ _ _ _ q92 q58
     (@Cash.Proof.both _ _ _ q89 _ q55 _ _ _ (@Cash.Proof.right1 _ _ q53 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q53 _)) (@Cash.Proof.aj _ _ q89 q55) (@Cash.Proof.aj _ _ _ _)) :);
     have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q93 q118 q126 :); have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q127 q130 :); (Cash.Proof.hfalse q131 :)
   exact Classical.byContradiction q132)

theorem owe_sup {a : g.R} (ha : a ≤ 0) :
    (X ⊔ Z).owe (Y ⊔ Z) a ≤ X.owe Y a := by
  have e : Z.owe Z a = 0 := by rw [owe_eq_zero]; (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ x from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair Z Z (joint Z Z)
                                                     have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                     exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ a q1) q1) (@Joint.last _ A V Z Z (joint Z Z) _ q4)); intro _ _); 
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 _
                                                          have q2 := @Scale.instIsStrictOrderedRingR g
                                                          let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                          have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                          have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ha
                                                          have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q9
                                                          have q11 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) (@Cash.Proof.ajs _ _ _ _)) q10
                                                            (Cash.Proof.left1 _ _ _ _ _ q9 q11)
                                                          have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q16 := fun (q1 : ¬qi1 + a ≤ qi1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q14) :)
                                                          exact Classical.byContradiction q16)
  have h := X.owe_sort Z Y Z a
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
     (@owe_nonneg g A V (X ⊓ Z) (Y ⊓ Z) a)
   have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azr _ _ _)
   have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (owe (X ⊓ Z) (Y ⊓ Z) a)
   have q7 := @Cash.Proof.normAtom (Scale.R g) q3 (owe (X ⊔ Z) (Y ⊔ Z) a)
   have q8 := Cash.Proof.normAdd _ _ _ _ _ q6 q7 (@Cash.Proof.aj _ _ _ _)
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe (X ⊓ Z) (Y ⊓ Z) a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe (X ⊔ Z) (Y ⊔ Z) a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q12 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (owe (X ⊓ Z) (Y ⊓ Z) a) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (owe (X ⊔ Z) (Y ⊔ Z) a) 1 Cash.Proof.eps)))
   have q13 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q8 q11) q12
   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 h
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) q15
   have q17 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (owe (X ⊔ Z) (Y ⊔ Z) a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps))
   have q21 := fun (q1 : ¬owe (X ⊔ Z) (Y ⊔ Z) a ≤ owe X Y a) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q16 q17) (Cash.Proof.negLE _ _ _ q1) :);
     have q19 := (Cash.Proof.hadd _ _ _ _ _ q14 q18 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) q15 (@Cash.Proof.azr _ _ _)) :);
     have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q19 q9 :); (Cash.Proof.hfalse q20 :)
   exact Classical.byContradiction q21)

theorem owe_inf {a : g.R} (ha : a ≤ 0) :
    (X ⊓ Z).owe (Y ⊓ Z) a ≤ X.owe Y a := by
  have e : Z.owe Z a = 0 := by rw [owe_eq_zero]; (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ x from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair Z Z (joint Z Z)
                                                     have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                     exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ a q1) q1) (@Joint.last _ A V Z Z (joint Z Z) _ q4)); intro _ _); 
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 _
                                                          have q2 := @Scale.instIsStrictOrderedRingR g
                                                          let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                          have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                          have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ha
                                                          have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q9
                                                          have q11 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) (@Cash.Proof.ajs _ _ _ _)) q10
                                                            (Cash.Proof.left1 _ _ _ _ _ q9 q11)
                                                          have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q16 := fun (q1 : ¬qi1 + a ≤ qi1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q14) :)
                                                          exact Classical.byContradiction q16)
  have h := X.owe_sort Z Y Z a
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _))
     (@owe_nonneg g A V (X ⊔ Z) (Y ⊔ Z) a)
   have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azr _ _ _)
   have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (owe (X ⊓ Z) (Y ⊓ Z) a)
   have q7 := @Cash.Proof.normAtom (Scale.R g) q3 (owe (X ⊔ Z) (Y ⊔ Z) a)
   have q8 := Cash.Proof.normAdd _ _ _ _ _ q6 q7 (@Cash.Proof.ajs _ _ _ _)
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe (X ⊔ Z) (Y ⊔ Z) a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe (X ⊓ Z) (Y ⊓ Z) a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q12 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (owe (X ⊔ Z) (Y ⊔ Z) a) 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ (Cash.Proof.pre (owe (X ⊓ Z) (Y ⊓ Z) a) 1 Cash.Proof.eps)))
   have q13 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q8 q11) q12
   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 h
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (owe X Y a)) q15
   have q17 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (owe (X ⊓ Z) (Y ⊓ Z) a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (owe X Y a) 1 Cash.Proof.eps))
   have q21 := fun (q1 : ¬owe (X ⊓ Z) (Y ⊓ Z) a ≤ owe X Y a) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q16 q17) (Cash.Proof.negLE _ _ _ q1) :);
     have q19 := (Cash.Proof.hadd _ _ _ _ _ q14 q18 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) q15 (@Cash.Proof.azr _ _ _)) :);
     have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q19 q9 :); (Cash.Proof.hfalse q20 :)
   exact Classical.byContradiction q21)

theorem owe_clip (b : g.R) {a : g.R} (ha : a ≤ 0) :
    (X.clip b).owe (Y.clip b) a ≤ X.owe Y a :=
  (owe_inf _ _ _ ha).trans (owe_sup _ _ _ ha)


theorem tail_sup {a : g.R} (ha : a ≤ 0) :
    (X ⊔ Z).tail (Y ⊔ Z) a ≤ X.tail Y a := by
  have e : Z.tail Z a = 0 := by rw [tail_eq_zero]; (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ x from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair Z Z (joint Z Z)
                                                       have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                       exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ a q1) q1) (@Joint.last _ A V Z Z (joint Z Z) _ q4)); intro _ _); 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 _
                                                            have q2 := @Scale.instIsStrictOrderedRingR g
                                                            let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                            have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                            have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                            have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                                                            have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ha
                                                            have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q9
                                                            have q11 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                            have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) (@Cash.Proof.ajs _ _ _ _)) q10
                                                              (Cash.Proof.left1 _ _ _ _ _ q9 q11)
                                                            have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q16 := fun (q1 : ¬qi1 + a ≤ qi1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                              (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q14) :)
                                                            exact Classical.byContradiction q16)
  have h := X.tail_sort Z Y Z a
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tail (X ⊔ Z) (Y ⊔ Z) a
   let q3 := tail X Y a
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q6
   let q8 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q9 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q7 q9
   have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.azr _ _ _)) (@tail_nonneg g A V X Y a)
   have q14 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := @Cash.Proof.preR (Scale.R g) _ q3 q8 Cash.Proof.eps q8 1 (@Cash.Proof.epsR (Scale.R g) q5 q8)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 (@Eq.refl Bool true)
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   let q19 := Cash.Proof.pre q3 1 q8
   have q20 := @Cash.Proof.aj (Scale.R g) q5 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
   have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero (Scale.R g) q5)
   have q23 := Cash.Proof.powDouble _ _ _ _ q22 (@Cash.Proof.mzl (Scale.R g) q5 Cash.Proof.z)
   have q24 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q3 _ (@Cash.Proof.normAtom (Scale.R g) q5 q3)) q25
   have q27 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps))
   let q28 := tail (X ⊓ Z) (Y ⊓ Z) a
   have q29 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q28)
   have q30 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   have q32 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q5 q2)) q15
   have q33 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q28 2 Cash.Proof.eps)) q18
   have q34 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q29 q31) q32 q33
   have q35 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q28 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q38 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q26 q23 q27) (Cash.Proof.normNeg _ _ _ q34 q37) (@Cash.Proof.ajs _ _ _ _)
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 h
   have q40 := Cash.Proof.hadd _ _ _ _ _ q39 (@Cash.Proof.hsq _ _ _ _ q31) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.aj _ _ _ _))
   have q41 := @Cash.Proof.preL (Scale.R g) _ q3 Cash.Proof.eps q8 q8 1 (@Cash.Proof.epsL (Scale.R g) q5 q8)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q44 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps))
   have q48 := fun (q1 : ¬q2 ≤ q3) => have q11 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :); have q13 := (Cash.Proof.hadd _ _ _ _ _ q11 q12 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q21 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q11 (Cash.Proof.mulR _ _ _ _ _ _ q15 q17 q20) :); have q45 := (Cash.Proof.hmul _ _ _ _ _ q12 q11
     (Cash.Proof.mulR _ _ _ _ _ _ q42 q43 q44) :); have q46 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q40 q45 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 q46 (@Cash.Proof.both _ _ q18 _ _ _ _ _ _ q36 (@Cash.Proof.cLeaf _ _ q19 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q47 :)
   exact Classical.byContradiction q48)

theorem tail_inf {a : g.R} (ha : a ≤ 0) :
    (X ⊓ Z).tail (Y ⊓ Z) a ≤ X.tail Y a := by
  have e : Z.tail Z a = 0 := by rw [tail_eq_zero]; (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ x from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair Z Z (joint Z Z)
                                                       have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                       exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ a q1) q1) (@Joint.last _ A V Z Z (joint Z Z) _ q4)); intro _ _); 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 _
                                                            have q2 := @Scale.instIsStrictOrderedRingR g
                                                            let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                            have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                            have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                            have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                                                            have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 ha
                                                            have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q9
                                                            have q11 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                            have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) (@Cash.Proof.ajs _ _ _ _)) q10
                                                              (Cash.Proof.left1 _ _ _ _ _ q9 q11)
                                                            have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q16 := fun (q1 : ¬qi1 + a ≤ qi1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                              (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q14) :)
                                                            exact Classical.byContradiction q16)
  have h := X.tail_sort Z Y Z a
  rw [e] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tail (X ⊓ Z) (Y ⊓ Z) a
   let q3 := tail X Y a
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   let q6 := tail (X ⊔ Z) (Y ⊔ Z) a
   have q7 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero (Scale.R g) q5)
   have q10 := Cash.Proof.powDouble _ _ _ _ q9 (@Cash.Proof.mzl (Scale.R g) q5 Cash.Proof.z)
   have q11 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q3 _ (@Cash.Proof.normAtom _ _ q3)) q12
   have q14 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps))
   have q15 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2)
   have q16 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q6 _ (@Cash.Proof.normAtom _ _ q6)) q8
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   have q20 := @Cash.Proof.ajs (Scale.R g) q5 q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 2 Cash.Proof.eps))
   have q21 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q17) q18 q20
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q6 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q13 q10 q14) (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.ajs _ _ _ _)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 h
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q27
   let q29 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q30 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q2) q28 q30
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
   have q34 := @Cash.Proof.preR (Scale.R g) _ q3 q29 Cash.Proof.eps q29 1 (@Cash.Proof.epsR (Scale.R g) q5 q29)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 (@Eq.refl Bool true)
   let q36 := Cash.Proof.pre q3 1 q29
   have q37 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps))
   have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl
     (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (@tail_nonneg g A V X Y a)
   have q41 := @Cash.Proof.preL (Scale.R g) _ q3 Cash.Proof.eps q29 q29 1 (@Cash.Proof.epsL (Scale.R g) q5 q29)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 (@Eq.refl Bool true)
   have q43 := @Cash.Proof.aj (Scale.R g) q5 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q47 := fun (q1 : ¬q2 ≤ q3) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hmul _ _ _ _ _ q32 q38 (Cash.Proof.mulL _ _ _ _ _ _ q35 q33 q37) :);
     have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 q39 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _))
     (@Cash.Proof.aj _ _ _ _)) :); have q44 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.hadd _ _ _ _ _ _ _ q32 q38 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr _ _ _))) (Cash.Proof.mulL _ _ _ _ _ _ q17 q42 q43) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q40 q44 (@Cash.Proof.both _ _ _ _ q19 _ _ _ _ (@Cash.Proof.left1 _ _ _ _ q19 _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.cLeaf _ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) :); have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (@Cash.Proof.hsq _ q5 _ _ q8) q45 q22 :); (Cash.Proof.hfalse q46 :)
   exact Classical.byContradiction q47)

theorem tail_clip (b : g.R) {a : g.R} (ha : a ≤ 0) :
    (X.clip b).tail (Y.clip b) a ≤ X.tail Y a :=
  (tail_inf _ _ _ ha).trans (tail_sup _ _ _ ha)

theorem d₁_clip (b : g.R) : (X.clip b).d₁ (Y.clip b) ≤ X.d₁ Y :=
  add_le_add (X.owe_clip Y b le_rfl) (Y.owe_clip X b le_rfl)

end Pt
end OAI.NumberTheory.RankCircuits.Arena
