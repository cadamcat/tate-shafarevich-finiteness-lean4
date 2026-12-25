-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Flat
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

theorem Obj.mass_nonneg (V : A.Obj) : 0 ≤ V.mass := by
  (suffices q0 : (Scale.R g) → (Scale.R g) → @LE.le (Scale.R g) _ 0 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (mass V) (const V) Pt.pair 0 0 (Pt.joint 0 0)
      have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
      exact Joint.stat_le _ (@Joint.stat_zero g A V 0 0 (Pt.joint 0 0)) q1 (@Joint.last _ A V 0 0 (Pt.joint 0 0) _ q4)); intro _ _)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q4
   have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q11 := fun (q1 : @Not (@LE.le (Scale.R g) _ 0 1)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos (Scale.R g) q3
     (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
   exact Classical.byContradiction q11)

@[simp] theorem Obj.const_zero : V.const 0 = 0 := rfl

namespace Pt
variable (X Y : V.Pt)

theorem d_nonneg : 0 ≤ X.d Y := (Scale.R.sqrt_props _).1

theorem norm_nonneg : 0 ≤ X.norm := d_nonneg ..

theorem d₁_nonneg : 0 ≤ X.d₁ Y := by (suffices q0 : ∀ (x y : Scale.R g), 0 ≤ |x - y| from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                         exact Joint.stat_le _ (@Joint.stat_zero g A V X Y (joint X Y)) (Joint.stat_d₁ _ q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                have q2 := @Scale.instIsStrictOrderedRingR g
                                                let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                have q4 := And.left (@Cash.Rules.abs_rule (Scale.R g) q3 (qi1 - qi2))
                                                have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                  (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q4
                                                have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (|qi1 - qi2|)
                                                have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q8 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps))
                                                have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                                have q12 := fun (q1 : ¬0 ≤ |qi1 - qi2|) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                  (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q5 q10 q7) :)
                                                exact Classical.byContradiction q12)

theorem owe_nonneg (a : g.R) : 0 ≤ X.owe Y a := by (suffices q0 : ∀ (x y : Scale.R g), 0 ≤ max (x - y + a) 0 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                       have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                       have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                       exact Joint.stat_le _ (@Joint.stat_zero g A V X Y (joint X Y)) (Joint.stat_owe _ a q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2
                                                              have q2 := @Scale.instIsStrictOrderedRingR g
                                                              let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                              have q4 := @Cash.Rules.max_rule (Scale.R g) q3 (qi1 - qi2 + a) 0
                                                              have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                                (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left (And.right q4))
                                                              have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (max (qi1 - qi2 + a) 0)
                                                              have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q8 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps))
                                                              have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                                              have q12 := fun (q1 : ¬0 ≤ max (qi1 - qi2 + a) 0) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                                (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q5 q10 q7) :)
                                                              exact Classical.byContradiction q12)

theorem tail_nonneg (a : g.R) : 0 ≤ X.tail Y a := d_nonneg ..

theorem d_comm : X.d Y = Y.d X := by
  have : X.d Y ^ 2 = Y.d X ^ 2 := by (suffices q0 : ∀ (x y : Scale.R g), (x - y) ^ 2 = (y - x) ^ 2 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                         exact Joint.stat_eq _ (Joint.stat_d _ q1 q2) (Joint.stat_d _ q2 q1) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 := (qi1 - qi2) ^ 2
                                                let q3 := (qi2 - qi1) ^ 2
                                                have q5 := @Scale.instIsStrictOrderedRingR g
                                                let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                have q7 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q7
                                                let q9 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                have q10 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q8 q10
                                                have q12 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                                                have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                have q14 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q9)
                                                have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                                have q16 := Cash.Proof.mulR _ _ _ _ _ _ q13 q15 (@Cash.Proof.aj _ _ _ _)
                                                have q17 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q9)
                                                have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                have q19 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                have q21 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs _ _ _ _)
                                                have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                                                have q23 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 q9) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
                                                have q25 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q11) (Cash.Proof.mulL _ _ _ _ _ _ q16 q21 q24)
                                                have q26 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q26
                                                have q28 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q27 q28
                                                have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q29) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q9 q9 _ _ _ _ q12 rfl)
                                                  (@Cash.Proof.mLeaf _ _ q9 _ _ _ _ _ q14 rfl) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ _ q9 _ _ _ _ q17 rfl)
                                                  (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ q19 rfl) (@Cash.Proof.ajs _ _ _ _)) q24)
                                                have q31 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q32 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                have q34 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 q9) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                have q36 := Cash.Proof.normSub _ _ _ _ _ q25 (Cash.Proof.normNeg _ _ _ q30 q35) q35
                                                have q37 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q36 q4
                                                have q40 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q30 (@Cash.Proof.normNeg _ _ q3 _ _ q25 q35) q35) q38
                                                have q42 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                have q43 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q42
                                                have q45 := fun (q41 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q41 q43 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :);
                                                  (Cash.Proof.hfalse q44 :)
                                                have q48 := fun (q1 : ¬q2 = q3) => have q46 := (Or.resolve_left (Or.imp q37 q40 (Cash.Proof.neCases _ _ _ q1)) q45 :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz
                                                  (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
                                                exact Classical.byContradiction q48)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   let q5 := Cash.Proof.pre (d X Y) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q6
   let q8 := Cash.Proof.pre (d Y X) 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @Cash.Proof.aj (Scale.R g) q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y X)) q7 q10
   have q12 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (d X Y) (d Y X)) => @Cash.Proof.certify _ q4 _ _ _ _ q11 q2
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y X)) q14
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   have q17 := @Cash.Proof.ajs (Scale.R g) q4 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q15 q17
   have q19 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt (d Y X) (d X Y)) => Cash.Proof.certify _ _ _ _ q18 q13
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q21 (@Cash.Proof.azr (Scale.R g) q4 q16)
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (@d_nonneg g A V X Y)
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.azr (Scale.R g) q4 q9)
   have q26 := Cash.Proof.preB (d Y X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q8)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 rfl
   have q30 := Cash.Proof.mulL _ _ _ _ _ _ q27 q29 (@Cash.Proof.aj _ _ _ _)
   have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y X))
   have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y))
   have q34 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   let q36 := Cash.Proof.pre (d X Y) 2 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q35) q37
   let q39 := Cash.Proof.pre (d Y X) 2 Cash.Proof.eps
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q41 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q40
   have q42 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q27) q38 q41
   have q43 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 this
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q39) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q36) rfl
   have q46 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   have q47 := Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46)
   have q48 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q8)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.ajs _ _ _ q40)
   have q54 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q31 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.hadd _ _ _ _ _ q20 q23 q25) q30 :);
     have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q47 (Cash.Proof.hmul _ _ _ _ _ q20 q23 q51) (@Cash.Proof.right0 _ _ q40 _ _ _ _ (@Cash.Proof.left1 _ _ _ _ q40 _ _ q37 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
     have q53 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q31 q52 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q39 _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl
     (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :)
   have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y X)) q21 (@Cash.Proof.azr (Scale.R g) q4 q9)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 (@d_nonneg g A V Y X)
   have q58 := Cash.Proof.right0 _ _ _ _ _ q14 (@Cash.Proof.azl (Scale.R g) q4 q16)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 rfl
   have q60 := Cash.Proof.mulL _ _ _ _ _ _ q59 q35 (@Cash.Proof.ajs _ _ _ _)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj _ _ _ _)
   have q65 := @Cash.Proof.cLeaf (Scale.R g) q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := Cash.Proof.left0 _ _ _ _ _ q65 (@Cash.Proof.azl (Scale.R g) q4 q40)
   have q67 := @Cash.Proof.aj (Scale.R g) q4 q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 q8))
   have q70 := fun (q55 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q16)) => have q61 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q55 (Cash.Proof.hadd _ _ _ _ _ q57 q55 q58) q60 :);
     have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q43 (Cash.Proof.hmul _ _ _ _ _ q55 q57 q64) (Cash.Proof.right0 _ _ _ _ _ q66 q67) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q61 q68
     (@Cash.Proof.both _ _ _ _ q40 _ _ _ _ q37 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q69 :)
   have q72 := fun (q1 : ¬d X Y = d Y X) => Or.elim (Or.imp q12 q19 (Cash.Proof.neCases _ _ _ q1)) q54 q70
   exact Classical.byContradiction q72)

@[simp] theorem d_eq_zero : X.d Y = 0 ↔ X = Y := by
  rw [show (X.d Y = 0) = (X.d Y ^ 2 = 0) by simp]
  constructor
  · intro h; (focus (suffices q00 : (∀ (x y : Scale.R g), 0 ≤ (x - y) ^ 2) ∧ (∀ (x y : Scale.R g), (x - y) ^ 2 = 0 → x = y) from (by
                 obtain ⟨q0, q01⟩ := q00
                 set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                 have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                 have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                 have q6 := Joint.scalarEq _ (Joint.stat_d _ q1 q2) (@Joint.stat_zero g A V X Y (joint X Y)) h (@Joint.last _ A V X Y (joint X Y) _ q5)
                 have q10 := fun (q7 : Scale.R g) (q8 : Scale.R g) (q9 : ((q7 - q8) ^ 2 = 0 :)) => q01 _ _ q9
                 have q11 := Joint.peel _ _ q6 (@Joint.last _ A V X Y (joint X Y) _ q10)
                 exact Iff.mpr (Joint.rep_eq _ q1 q2) q11); refine ⟨?_, ?_⟩; intro _ _; rotate_left; intro _ _ _; rotate_left)) <;> 
                                  (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q2 := @Scale.instIsStrictOrderedRingR g
                                      let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                      have q4 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                                      have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                      have q6 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                      have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q6) rfl
                                      have q8 := Cash.Proof.mulR _ _ _ _ _ _ q5 q7 (@Cash.Proof.aj _ _ _ _)
                                      have q9 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                      have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q9) rfl
                                      have q11 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                                      have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                      have q13 := Cash.Proof.mulR _ _ _ _ _ _ q10 q12 (@Cash.Proof.ajs _ _ _ _)
                                      have q14 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                                      have q15 := @Cash.Proof.aLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.aj _ _ _ _)
                                      have q17 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q8 q13 q16)
                                      have q18 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q18
                                      have q20 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q19 q20
                                      have q22 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q21) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ q4 rfl)
                                        (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (Cash.Proof.preR qi1 _ _ _ 1 q6) rfl) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _
                                        (Cash.Proof.preL qi1 _ _ _ 1 q9) rfl) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ q11 rfl) (@Cash.Proof.ajs _ _ _ _)) q16)
                                      have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q24 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                      have q26 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q27 := Cash.Proof.both _ _ _ _ _ _ _ q25 q26 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                      have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q22 q27) (@Cash.Proof.azl _ _ _)
                                      have q31 := fun (q1 : ¬0 ≤ (qi1 - qi2) ^ 2) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q17 q29 q27) :)
                                      exact Classical.byContradiction q31)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 qi3
                                      have q3 := @Scale.instIsStrictOrderedRingR g
                                      let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                      let q5 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                      have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q6
                                      let q8 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                      have q9 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q7 q9
                                      have q11 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 qi2) => @Cash.Proof.certify _ q4 _ _ _ _ q10 q2
                                      have q13 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q13
                                      have q15 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q14 q15
                                      have q17 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt qi2 qi1) => Cash.Proof.certify _ _ _ _ q16 q12
                                      have q19 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                      have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q21 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q8)
                                      have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                                      have q23 := Cash.Proof.mulR _ _ _ _ _ _ q20 q22 (@Cash.Proof.aj _ _ _ _)
                                      have q24 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q8)
                                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                      have q26 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                      have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                      have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs _ _ _ _)
                                      have q29 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                                      have q30 := @Cash.Proof.aLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 q8) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj _ _ _ _)
                                      have q32 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ q16) (Cash.Proof.mulL _ _ _ _ _ _ q23 q28 q31)
                                      have q33 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q34 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                      have q36 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 q8) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                      have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (Cash.Proof.normNeg _ _ _ q32 q37) (@Cash.Proof.azl _ _ _)
                                      have q39 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 qi3
                                      have q42 := fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))) => have q40 := (Cash.Proof.hmul _ _ _ _ _ q18 q18
                                        (@Cash.Proof.mulL _ _ _ _ _ _ _ _ (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q8 q8 _ _ _ _ q19 rfl) (@Cash.Proof.mLeaf _ _ q8 q5 _ _ _ _ q21 rfl) (@Cash.Proof.aj _ _ _ _))
                                        (@Cash.Proof.mulR _ _ _ _ _ _ _ _ (@Cash.Proof.mLeaf _ _ q5 q8 _ _ _ _ q24 rfl) (@Cash.Proof.mLeaf _ _ q5 q5 _ _ _ _ q26 rfl) (@Cash.Proof.ajs _ _ _ _)) q31) :);
                                        have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q40 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
                                      have q45 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5))) => have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39
                                        (@Cash.Proof.hmul _ _ _ _ _ _ _ q43 q43 (Cash.Proof.mulL _ _ _ _ _ _ q23 q28 q31)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
                                      have q47 := fun (q1 : ¬qi1 = qi2) => Or.elim (Or.imp q11 q17 (Cash.Proof.neCases _ _ _ q1)) q42 q45
                                      exact Classical.byContradiction q47))
  · rintro rfl; (suffices q0 : ∀ (x y : Scale.R g), (x - x) ^ 2 = 0 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                    have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                    exact Joint.stat_eq _ (Joint.stat_d _ q1 q1) (@Joint.stat_zero g A V X X (joint X X)) (@Joint.last _ A V X X (joint X X) _ q4)); intro _ _); 
                        (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 _
                         let q2 := (qi1 - qi1) ^ 2
                         have q4 := @Scale.instIsStrictOrderedRingR g
                         let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                         have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q6
                         have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q7 q6
                         have q9 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q8) (@Cash.Proof.mzl (Scale.R g) q5 Cash.Proof.z)
                         have q10 := Cash.Proof.normNeg _ _ _ q9 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) q10 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q12 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q11 q3
                         have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q15 := Cash.Proof.normSub _ _ _ _ _ q9 q14 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                         have q16 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ q15 q13
                         have q18 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                         have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q18
                         have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                         have q24 := fun (q1 : ¬q2 = 0) => have q22 := (Or.resolve_left (Or.imp q12 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl
                           (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                         exact Classical.byContradiction q24)

@[simp] theorem d_self : X.d X = 0 := (d_eq_zero ..).mpr rfl
@[simp] theorem d_zero : X.d 0 = X.norm := rfl
@[simp] theorem zero_d : (0 : V.Pt).d X = X.norm := d_comm ..
@[simp] theorem norm_eq_zero : X.norm = 0 ↔ X = 0 := d_eq_zero ..
@[simp] theorem norm_zero : (0 : V.Pt).norm = 0 := d_self _

theorem pair_comm : X.pair Y = Y.pair X := by (suffices q0 : ∀ (x y : Scale.R g), x * y = y * x from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                  have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                  have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                  exact Joint.stat_eq _ (Joint.stat_pair _ q1 q2) (Joint.stat_pair _ q2 q1) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2
                                                         have q3 := @Scale.instIsStrictOrderedRingR g
                                                         let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                         have q5 := @Cash.Proof.epsR (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q5) rfl
                                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q6
                                                         have q8 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q8) rfl
                                                         have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q9
                                                         have q11 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q12 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q10 q11) q11
                                                         have q13 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * qi2) (qi2 * qi1)) => Cash.Proof.certify _ _ _ _ q12 q2
                                                         have q16 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi2 * qi1) (qi1 * qi2)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q10
                                                           (@Cash.Proof.normNeg _ _ _ _ _ q7 q11) q11) q14
                                                         have q18 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q18
                                                         have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19 (@Cash.Proof.azl
                                                           (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                         have q24 := fun (q1 : ¬qi1 * qi2 = qi2 * qi1) => have q22 := (Or.resolve_left (Or.imp q13 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q22
                                                           (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                                         exact Classical.byContradiction q24)
@[simp] theorem pair_zero : X.pair 0 = 0 := by (suffices q0 : ∀ (x y : Scale.R g), x * 0 = 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                   have q2 := Joint.stat_pair _ q1 (@Joint.rep_zero g A V X X (joint X X))
                                                   have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                   exact Joint.stat_eq _ q2 (@Joint.stat_zero g A V X X (joint X X)) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 _
                                                        have q3 := @Scale.instIsStrictOrderedRingR g
                                                        let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                        have q5 := @Cash.Proof.mzr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                        have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normZero (Scale.R g) q4) q5
                                                        have q7 := Cash.Proof.normNeg _ _ _ q6 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                        have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q7 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                        have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * 0) 0) => Cash.Proof.certify _ _ _ _ q8 q2
                                                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                        have q12 := Cash.Proof.normSub _ _ _ _ _ q6 q11 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                        have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (qi1 * 0)) => Cash.Proof.certify _ _ _ _ q12 q10
                                                        have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                        have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                        have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                          (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                        have q21 := fun (q1 : ¬qi1 * 0 = 0) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz
                                                          (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                        exact Classical.byContradiction q21)
@[simp] theorem zero_pair : (0 : V.Pt).pair X = 0 := by (suffices q0 : ∀ (x y : Scale.R g), 0 * x = 0 from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                            have q2 := Joint.stat_pair _ (@Joint.rep_zero g A V X X (joint X X)) q1
                                                            have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                            exact Joint.stat_eq _ q2 (@Joint.stat_zero g A V X X (joint X X)) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _
                                                                 have q3 := @Scale.instIsStrictOrderedRingR g
                                                                 let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                 have q5 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                 have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q5
                                                                 have q7 := Cash.Proof.normNeg _ _ _ q6 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q7 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                 have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (0 * qi1) 0) => Cash.Proof.certify _ _ _ _ q8 q2
                                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ q6 q11 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                 have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (0 * qi1)) => Cash.Proof.certify _ _ _ _ q12 q10
                                                                 have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                                 have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                                   (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                                 have q21 := fun (q1 : ¬0 * qi1 = 0) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19
                                                                   (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                 exact Classical.byContradiction q21)
@[simp] theorem tr_zero : (0 : V.Pt).tr = 0 := by (suffices q0 : (Scale.R g) → (Scale.R g) → @Eq (Scale.R g) 0 0 from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q1 := Joint.stat_tr _ (@Joint.rep_zero g A V 0 0 (joint 0 0))
                                                      have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                      exact Joint.stat_eq _ q1 (@Joint.stat_zero g A V 0 0 (joint 0 0)) (@Joint.last _ A V 0 0 (joint 0 0) _ q4)); intro _ _); 
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q3 := @Scale.instIsStrictOrderedRingR g
                                                                    let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q5 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                    have q7 := fun (q2 : @Cash.Proof.cmp (Scale.R g) _ Cash.Proof.Kind.gt 0 0) => Cash.Proof.certify _ _ _ _ q6 q2
                                                                    have q9 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                    have q10 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q9
                                                                    have q12 := fun (q8 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q11 := (Cash.Proof.hadd _ _ _ _ _ q8 q10 (@Cash.Proof.azl
                                                                      (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q11 :)
                                                                    have q15 := fun (q1 : @Not (@Eq (Scale.R g) 0 0)) => have q13 := (Or.resolve_left (Or.imp q7 q7 (Cash.Proof.neCases _ _ _ q1)) q12 :);
                                                                      have q14 := (Cash.Proof.hadd _ _ _ _ _ q13 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q14 :)
                                                                    exact Classical.byContradiction q15)
@[simp] theorem pair_self : X.pair X = X.norm ^ 2 := by (suffices q0 : ∀ (x y : Scale.R g), x * x = x ^ 2 from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                            have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                            exact Joint.stat_eq _ (Joint.stat_pair _ q1 q1) (Joint.stat_norm _ q1) (@Joint.last _ A V X X (joint X X) _ q4)); intro _ _); 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _
                                                                 have q3 := @Scale.instIsStrictOrderedRingR g
                                                                 let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                 have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1)
                                                                 have q6 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                                                 have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                 have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q7
                                                                 have q9 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q10 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) (Cash.Proof.normNeg _ _ _ q8 q9) q9
                                                                 have q11 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * qi1) (qi1 ^ 2)) => Cash.Proof.certify _ _ _ _ q10 q2
                                                                 have q13 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) q9
                                                                 have q15 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 ^ 2) (qi1 * qi1)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q13 q9) q12
                                                                 have q17 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have q18 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q17
                                                                 have q20 := fun (q16 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q19 := (Cash.Proof.hadd _ _ _ _ _ q16 q18 (@Cash.Proof.azl
                                                                   (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q19 :)
                                                                 have q23 := fun (q1 : ¬qi1 * qi1 = qi1 ^ 2) => have q21 := (Or.resolve_left (Or.imp q11 q15 (Cash.Proof.neCases _ _ _ q1)) q20 :); have q22 := (Cash.Proof.hadd _ _ _ _ _ q21
                                                                   (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q22 :)
                                                                 exact Classical.byContradiction q23)
theorem d_sq : X.d Y ^ 2 = X.norm ^ 2 + Y.norm ^ 2 - 2 * X.pair Y := by (suffices q0 : ∀ (x y : Scale.R g), (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                            have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                            have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                            exact Joint.stat_eq _ (Joint.stat_d _ q1 q2) (@Joint.stat_sub g A V X Y _ _ _ _ _ (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _
                                                                              (@Joint.stat_norm g A V X Y _ X _ q1) (@Joint.stat_norm g A V X Y _ Y _ q2)) (@Joint.stat_mul g _ _ _ _ _ _ _ X Y _ _ _ _
                                                                              (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ X _ Y _ q1 q2))) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1 qi2
                                                                                   let q2 := (qi1 - qi2) ^ 2
                                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   let q4 := qi1 ^ 2 + qi2 ^ 2 - 2 * (qi1 * qi2)
                                                                                   have q6 := @Scale.instIsStrictOrderedRingR g
                                                                                   let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                                                   have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1)
                                                                                   have q9 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                                                   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                                                   have q11 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2)
                                                                                   have q12 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                                                   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                                                   have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (Cash.Proof.pre qi2 2 Cash.Proof.eps))
                                                                                   have q15 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) (Cash.Proof.powDouble _ _ _ _ q11 q13) q14
                                                                                   let q16 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                                                   have q17 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q16)
                                                                                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                                   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q18
                                                                                   let q20 := Cash.Proof.pre qi1 1 q16
                                                                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q20) rfl
                                                                                   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) q19 q21
                                                                                   have q23 := @Cash.Proof.cLeaf (Scale.R g) q7 q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q24 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q22 q23) (@Cash.Proof.aj _ _ _ _)
                                                                                   have q25 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q25
                                                                                   have q27 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                                                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q26 q27
                                                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                                                                   have q30 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q16)
                                                                                   have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                                                                                   have q32 := Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@Cash.Proof.aj _ _ _ _)
                                                                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                                   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q33 q10 (@Cash.Proof.ajs _ _ _ _)
                                                                                   have q35 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                                                                                   have q36 := @Cash.Proof.aLeaf (Scale.R g) q7 q20 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj _ _ _ _)
                                                                                   have q38 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q28) (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q37)
                                                                                   have q39 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q40 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                   have q42 := @Cash.Proof.cLeaf (Scale.R g) q7 q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                   have q44 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q38 q43) q43
                                                                                   have q45 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q44 q5
                                                                                   have q48 := fun (q46 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q4 _ _ _ q38
                                                                                     (@Cash.Proof.normNeg _ _ q4 _ _ q24 q43) q43) q46
                                                                                   have q50 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                   have q51 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q50
                                                                                   have q53 := fun (q49 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q52 := (Cash.Proof.hadd _ _ _ _ _ q49 q51 (@Cash.Proof.azl
                                                                                     (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q52 :)
                                                                                   have q56 := fun (q1 : ¬q2 = q4) => have q54 := (Or.resolve_left (Or.imp q45 q48 (Cash.Proof.neCases _ _ _ q1)) q53 :);
                                                                                     have q55 := (Cash.Proof.hadd _ _ _ _ _ q54 (@Cash.Proof.hz (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q55 :)
                                                                                   exact Classical.byContradiction q56)
theorem d_sq_pair : X.d Y ^ 2 = X.pair X + Y.pair Y - 2 * X.pair Y := by (suffices q0 : ∀ (x y : Scale.R g), (x - y) ^ 2 = x * x + y * y - 2 * (x * y) from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                             have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                             have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                             exact Joint.stat_eq _ (Joint.stat_d _ q1 q2) (@Joint.stat_sub g A V X Y _ _ _ _ _ (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _
                                                                               (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ X _ X _ q1 q1) (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ Y _ Y _ q2 q2)) (@Joint.stat_mul g _ _ _ _ _ _ _ X Y _ _ _ _
                                                                               (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ X _ Y _ q1 q2))) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 qi2
                                                                                    let q2 := (qi1 - qi2) ^ 2
                                                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                    let q4 := qi1 * qi1 + qi2 * qi2 - 2 * (qi1 * qi2)
                                                                                    have q6 := @Scale.instIsStrictOrderedRingR g
                                                                                    let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                                                    have q8 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                                                    have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q9
                                                                                    have q11 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
                                                                                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                                                    have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q12
                                                                                    have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                      (Cash.Proof.pre qi2 2 Cash.Proof.eps))
                                                                                    let q15 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                                                    have q16 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q15)
                                                                                    have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                                                    have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q17
                                                                                    let q19 := Cash.Proof.pre qi1 1 q15
                                                                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q19) rfl
                                                                                    have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) q18 q20
                                                                                    have q22 := @Cash.Proof.cLeaf (Scale.R g) q7 q19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                    have q23 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q10 q13 q14) (Cash.Proof.normNeg _ _ _ q21 q22) (@Cash.Proof.aj _ _ _ _)
                                                                                    have q24 := @Cash.Proof.cLeaf (Scale.R g) q7 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q24
                                                                                    have q26 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q25 q26
                                                                                    have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                                                                    have q29 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q15)
                                                                                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                                    have q31 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.aj _ _ _ _)
                                                                                    have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                                                                                    have q33 := Cash.Proof.mulR _ _ _ _ _ _ q32 q9 (@Cash.Proof.ajs _ _ _ _)
                                                                                    have q34 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                      (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                                                                                    have q35 := @Cash.Proof.aLeaf (Scale.R g) q7 q19 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                    have q36 := Cash.Proof.both _ _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj _ _ _ _)
                                                                                    have q37 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q27) (Cash.Proof.mulL _ _ _ _ _ _ q31 q33 q36)
                                                                                    have q38 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q39 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                    have q41 := @Cash.Proof.cLeaf (Scale.R g) q7 q19 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                    have q43 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q37 q42) q42
                                                                                    have q44 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q43 q5
                                                                                    have q47 := fun (q45 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q4 _ _ _ q37
                                                                                      (@Cash.Proof.normNeg _ _ q4 _ _ q23 q42) q42) q45
                                                                                    have q49 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q50 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q49
                                                                                    have q52 := fun (q48 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q51 := (Cash.Proof.hadd _ _ _ _ _ q48 q50 (@Cash.Proof.azl
                                                                                      (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q51 :)
                                                                                    have q55 := fun (q1 : ¬q2 = q4) => have q53 := (Or.resolve_left (Or.imp q44 q47 (Cash.Proof.neCases _ _ _ q1)) q52 :);
                                                                                      have q54 := (Cash.Proof.hadd _ _ _ _ _ q53 (@Cash.Proof.hz (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q54 :)
                                                                                    exact Classical.byContradiction q55)

theorem d₁_comm : X.d₁ Y = Y.d₁ X := by (suffices q0 : ∀ (x y : Scale.R g), |x - y| = |y - x| from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                            have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                            have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                            exact Joint.stat_eq _ (Joint.stat_d₁ _ q1 q2) (Joint.stat_d₁ _ q2 q1) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 := qi1 - qi2
                                                   let q3 := |q2|
                                                   let q4 := qi2 - qi1
                                                   let q5 := |q4|
                                                   have q7 := @Scale.instIsStrictOrderedRingR g
                                                   let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                                                   let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                   have q10 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q10
                                                   let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                   have q14 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q13
                                                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q11 q14
                                                   have q16 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => @Cash.Proof.certify _ q8 _ _ _ _ q15 q6
                                                   have q18 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q18
                                                   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q19 (@Cash.Proof.ajs (Scale.R g) q8 q20 q21)
                                                   have q23 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q22 q17
                                                   let q26 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                   have q27 := @Cash.Proof.cLeaf (Scale.R g) q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q27
                                                   let q29 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                                   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q28 (@Cash.Proof.ajs (Scale.R g) q8 q30 q31)
                                                   let q33 := Cash.Proof.node q31 q21
                                                   have q34 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q31 q21) (@Cash.Proof.aj (Scale.R g) q8 q33 q30)
                                                   have q36 := fun (q25 : |q4| = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q32 q19 q34) q25
                                                   have q38 := @Cash.Proof.cLeaf (Scale.R g) q8 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q39 := @Cash.Proof.cLeaf (Scale.R g) q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                   let q42 := Cash.Proof.node q41 q21
                                                   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                   have q44 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q41 q21) (@Cash.Proof.aj (Scale.R g) q8 q42 q43)
                                                   have q45 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q32 q40) q19 q44
                                                   have q47 := fun (q37 : |q4| = -q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q37
                                                   have q48 := And.right (@Cash.Rules.abs_rule (Scale.R g) q8 q4)
                                                   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg _ _ q2 _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q41 q43 _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1)
                                                     (@Cash.Proof.normNeg _ _ qi2 q30 q43 (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q39) (@Cash.Proof.aj _ _ q41 q43)) (@Cash.Proof.both _ _ q41 q43 q31 q30 _ _ _ q27
                                                     (@Cash.Proof.cLeaf _ _ q29 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))) q40
                                                   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q50 (@Cash.Proof.right1 _ _ q41 q43 q20 _ _ (@Cash.Proof.aj _ _ q20 q43) (@Cash.Proof.aj _ _ q41 _))
                                                   have q52 := And.right (@Cash.Rules.abs_rule (Scale.R g) q8 q2)
                                                   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (And.left (And.right q52))
                                                   have q58 := @Cash.Proof.cLeaf (Scale.R g) q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q59 := Cash.Proof.both _ _ _ _ _ _ _ q27 q58 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q41 q43 _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) (@Cash.Proof.normNeg _ _ qi2 q30 q43 (@Cash.Proof.normAtom
                                                     (Scale.R g) q8 qi2) q39) (@Cash.Proof.aj _ _ q41 q43)) q59
                                                   have q61 := @Cash.Proof.aj (Scale.R g) q8 q31 (Cash.Proof.node q20 q30)
                                                   have q62 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q20 q30) q61
                                                   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q60 q62
                                                   have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 (And.left q52)
                                                   have q69 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q13)) => have q56 := (fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                     (Cash.Proof.node q33 q30)) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q24 q49 (@Cash.Proof.both _ _ _ q13 q33 q30 q31 _ _ (@Cash.Proof.right1 _ _ q31 q21 _ _ q31 q18
                                                     (@Cash.Proof.azr _ _ q31)) (@Cash.Proof.aj _ _ q13 q30) (@Cash.Proof.aj _ _ q31 _)) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q54
                                                     (@Cash.Proof.both _ _ q41 _ q31 _ _ _ _ q27 (@Cash.Proof.both _ _ q20 q43 q13 q30 _ _ _ q10 (@Cash.Proof.cLeaf _ _ q29 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))
                                                     (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :) :); have q67 := (fun (q57 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q42 q43)) =>
                                                     have q65 := (Cash.Proof.hadd _ _ _ _ _ q24 q57 (@Cash.Proof.both _ _ _ q13 q42 q43 q41 _ _ (@Cash.Proof.right1 _ _ q41 q21 _ _ q41 q18 (@Cash.Proof.azr _ _ q41))
                                                     (@Cash.Proof.aj _ _ q13 q43) (@Cash.Proof.aj _ _ q41 _)) :); have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q65 (@Cash.Proof.both _ _ q31 _ q41 _ _ _ _ q38
                                                     (@Cash.Proof.both _ _ q20 q30 q13 q43 _ _ _ q10 q39 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q66 :) :);
                                                     (Or.elim (Or.imp q36 q47 (And.right (And.right q48))) q56 q67 :)
                                                   have q73 := fun (q71 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q13 _ (@Cash.Proof.normSub _ _ qi1 qi2 q41 q43 _ (@Cash.Proof.normAtom
                                                     (Scale.R g) q8 qi1) (@Cash.Proof.normNeg _ _ qi2 q30 q43 (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q39) (@Cash.Proof.aj _ _ q41 q43)) q11 (@Cash.Proof.left1 _ _ q41 q43 q13 _ _
                                                     (@Cash.Proof.ajs _ _ q43 q13) (@Cash.Proof.aj _ _ q41 _))) q71
                                                   have q76 := fun (q74 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q13 _ q60 q11 (@Cash.Proof.left1 _ _ q31 q30 q13 _ _
                                                     (@Cash.Proof.ajs _ _ q30 q13) (@Cash.Proof.aj _ _ q31 _))) q74
                                                   have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (@Cash.Proof.normNeg _ _ _ _ _
                                                     (Cash.Proof.normNeg _ _ _ q32 q40) q59) (@Cash.Proof.right0 _ _ q31 q30 _ _ _ (@Cash.Proof.ajs _ _ _ q31) (@Cash.Proof.aj _ _ _ q30))) (And.left (And.right q48))
                                                   have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 q4 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (Cash.Proof.normNeg _ _ _ q32 q40)
                                                     (@Cash.Proof.right0 _ _ q41 q43 _ _ _ (@Cash.Proof.ajs _ _ _ q41) (@Cash.Proof.aj _ _ _ q43))) (And.left q48)
                                                   have q88 := fun (q70 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q21 q20)) => have q81 := (fun (q77 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q41
                                                     (Cash.Proof.node q13 q43))) => have q79 := (Cash.Proof.hadd _ _ _ _ _ q70 q77 (@Cash.Proof.both _ _ q21 q20 q41 _ q42 q43 _ (@Cash.Proof.ajs _ _ q21 q41)
                                                     (@Cash.Proof.right0 _ _ q13 q43 q20 _ q43 q10 (@Cash.Proof.azl _ _ q43)) (@Cash.Proof.aj (Scale.R g) q8 q42 q43)) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q79
                                                     (@Cash.Proof.both _ _ _ q30 q42 q43 _ _ _ (@Cash.Proof.both _ _ q31 _ q41 q21 _ _ _ q38 q18 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) q39 (@Cash.Proof.azl
                                                     (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :) :); have q86 := (fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q31 (Cash.Proof.node q13 q30))) =>
                                                     have q84 := (Cash.Proof.hadd _ _ _ _ _ q70 q82 (@Cash.Proof.both _ _ q21 q20 q31 _ q33 q30 _ (@Cash.Proof.ajs _ _ q21 q31) (@Cash.Proof.right0 _ _ q13 q30 q20 _ q30 q10
                                                     (@Cash.Proof.azl _ _ q30)) (@Cash.Proof.aj (Scale.R g) q8 q33 q30)) :); have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q84 (@Cash.Proof.both _ _ _ q43 q33 q30 _ _ _
                                                     (@Cash.Proof.both _ _ q41 _ q31 q21 _ _ _ q27 q18 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) q58 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q85 :) :);
                                                     (Or.elim (Or.imp q73 q76 (And.right (And.right q52))) q81 q86 :)
                                                   have q90 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q16 q23 (Cash.Proof.neCases _ _ _ q1)) q69 q88
                                                   exact Classical.byContradiction q90)
@[simp] theorem d₁_self : X.d₁ X = 0 := by (suffices q0 : ∀ (x y : Scale.R g), |x - x| = 0 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                               have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                               exact Joint.stat_eq _ (Joint.stat_d₁ _ q1 q1) (@Joint.stat_zero g A V X X (joint X X)) (@Joint.last _ A V X X (joint X X) _ q4)); intro _ _); 
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _
                                                    let q2 := qi1 - qi1
                                                    have q4 := @Scale.instIsStrictOrderedRingR g
                                                    let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                    have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q6
                                                    have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q7 q6
                                                    let q9 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                                                    have q10 := @Cash.Proof.cLeaf (Scale.R g) q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|q2|)) q10
                                                    have q12 := @Cash.Proof.azl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                    have q14 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q12) q3
                                                    have q17 := fun (q15 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normNeg _ _ q2 _ _ q8
                                                      (@Cash.Proof.azl _ _ _)) q11 q12) q15
                                                    have q18 := And.right (@Cash.Rules.abs_rule (Scale.R g) q5 q2)
                                                    have q22 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt |q2| 0) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normZero _ _) q11 q12) q20
                                                    have q25 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 |q2|) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|q2|))
                                                      (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q23
                                                    have q27 := And.left (@Cash.Rules.abs_rule (Scale.R g) q5 q2)
                                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|q2|)) (@Cash.Proof.normNeg _ _ _ _ _
                                                      (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q27
                                                    have q29 := @Cash.Proof.cLeaf (Scale.R g) q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q31 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q28 q29)
                                                    have q37 := fun (q1 : ¬|q2| = 0) => have q32 := (Or.resolve_left (Or.imp q22 q25 (Cash.Proof.neCases _ _ _ q1)) q31 :); have q34 := (fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                      (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q19 q32 q29) :); have q35 := (Or.resolve_left (Or.imp q14 q17 (And.right (And.right q18))) q34 :);
                                                      (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q35 q32 q29) :)
                                                    exact Classical.byContradiction q37)
@[simp] theorem d₁_eq_zero : X.d₁ Y = 0 ↔ X = Y := by
  exact ⟨fun h => by (focus (suffices q00 : (∀ (x y : Scale.R g), 0 ≤ |x - y|) ∧ (∀ (x y : Scale.R g), |x - y| = 0 → x = y) from (by
                         obtain ⟨q0, q01⟩ := q00
                         set_option backward.isDefEq.respectTransparency false in
                         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                         have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                         have q6 := Joint.scalarEq _ (Joint.stat_d₁ _ q1 q2) (@Joint.stat_zero g A V X Y (joint X Y)) h (@Joint.last _ A V X Y (joint X Y) _ q5)
                         have q10 := fun (q7 : Scale.R g) (q8 : Scale.R g) (q9 : |q7 - q8| = 0) => q01 _ _ q9
                         have q11 := Joint.peel _ _ q6 (@Joint.last _ A V X Y (joint X Y) _ q10)
                         exact Iff.mpr (Joint.rep_eq _ q1 q2) q11); refine ⟨?_, ?_⟩; intro _ _; rotate_left; intro _ _ _; rotate_left)) <;> 
                                          (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2
                                              have q2 := @Scale.instIsStrictOrderedRingR g
                                              let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                              have q4 := And.left (@Cash.Rules.abs_rule (Scale.R g) q3 (qi1 - qi2))
                                              have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q4
                                              have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (|qi1 - qi2|)
                                              have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q8 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps))
                                              have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                              have q12 := fun (q1 : ¬0 ≤ |qi1 - qi2|) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q5 q10 q7) :)
                                              exact Classical.byContradiction q12)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 qi3
                                              have q3 := @Scale.instIsStrictOrderedRingR g
                                              let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                              let q5 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                              have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q6
                                              let q8 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                              let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                              let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                              have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q7 (@Cash.Proof.aj (Scale.R g) q4 q9 q10)
                                              have q12 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 qi2) => @Cash.Proof.certify _ q4 _ _ _ _ q11 q2
                                              have q14 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q14
                                              have q16 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                              have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q15 q16
                                              have q18 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt qi2 qi1) => Cash.Proof.certify _ _ _ _ q17 q13
                                              have q20 := @Cash.Proof.normAtom (Scale.R g) q4 (|qi1 - qi2|)
                                              let q21 := Cash.Proof.pre |qi1 - qi2| 1 Cash.Proof.eps
                                              have q22 := @Cash.Proof.cLeaf (Scale.R g) q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q23 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                              have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (Cash.Proof.normNeg _ _ _ q20 q22) q23
                                              have q25 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 qi3
                                              have q26 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q27 := Cash.Proof.both _ _ _ _ _ _ _ q14 q26 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                              have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg _ _ _ _ _ q17 (@Cash.Proof.both _ _ _ _ q9 q10 _ _ _ (@Cash.Proof.cLeaf _ _ q8 _ _ rfl) q6 (@Cash.Proof.azl _ _ _))) q27
                                              have q29 := Cash.Proof.normSub _ _ _ _ _ q20 q28 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                              have q30 := And.right (@Cash.Rules.abs_rule (Scale.R g) q4 (qi1 - qi2))
                                              have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (And.left (And.right q30))
                                              have q33 := @Cash.Proof.cLeaf (Scale.R g) q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q35 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q9 q10)) => have q32 := (Cash.Proof.hadd _ _ _ _ _ q31 q19 (@Cash.Proof.both _ _ _ _ q9 q10 _ _ _
                                                (@Cash.Proof.left1 _ _ _ _ q9 _ _ (@Cash.Proof.cLeaf _ _ q8 _ _ rfl) (@Cash.Proof.azr _ _ _)) q6 (@Cash.Proof.azr _ _ _)) :);
                                                have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q32 q33 :); (Cash.Proof.hfalse q34 :)
                                              have q37 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q6 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                              have q39 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q9
                                              have q40 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q9) q10
                                              have q41 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q17 q38) (Cash.Proof.right0 _ _ _ _ _ q39 q40)
                                              have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left q30)
                                              have q45 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5))) => have q43 := (Cash.Proof.hadd _ _ _ _ _ q42 q36
                                                (@Cash.Proof.both _ _ _ q10 _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q9 _ _ _ q14 (@Cash.Proof.azr _ _ _)) q26 (@Cash.Proof.azr _ _ _)) :);
                                                have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q43 q33 :); (Cash.Proof.hfalse q44 :)
                                              have q47 := fun (q1 : ¬qi1 = qi2) => Or.elim (Or.imp q12 q18 (Cash.Proof.neCases _ _ _ q1)) q35 q45
                                              exact Classical.byContradiction q47)), by rintro rfl; simp⟩

/-! ## Algebra of points -/

@[simp] theorem add_zero_pt : X + 0 = X := by (suffices q0 : ∀ (x y : Scale.R g), x + 0 = x from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                  have q2 := Joint.rep_add _ q1 (@Joint.rep_zero g A V X X (joint X X))
                                                  have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                  exact Iff.mpr (Joint.rep_eq _ q2 q1) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       have q3 := @Scale.instIsStrictOrderedRingR g
                                                       let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                       have q5 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                       have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normZero (Scale.R g) q4) q5
                                                       have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (Cash.Proof.normNeg _ _ _ q6 q7) q7
                                                       have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + 0) qi1) => Cash.Proof.certify _ _ _ _ q8 q2
                                                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q7
                                                       have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 (qi1 + 0)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q11 q7) q10
                                                       have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                       have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                       have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                         (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                       have q21 := fun (q1 : ¬qi1 + 0 = qi1) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz
                                                         (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                       exact Classical.byContradiction q21)
@[simp] theorem zero_add_pt : 0 + X = X := by (suffices q0 : ∀ (x y : Scale.R g), 0 + x = x from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                  have q2 := Joint.rep_add _ (@Joint.rep_zero g A V X X (joint X X)) q1
                                                  have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                  exact Iff.mpr (Joint.rep_eq _ q2 q1) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       have q3 := @Scale.instIsStrictOrderedRingR g
                                                       let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                       have q5 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                       have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q5
                                                       have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (Cash.Proof.normNeg _ _ _ q6 q7) q7
                                                       have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (0 + qi1) qi1) => Cash.Proof.certify _ _ _ _ q8 q2
                                                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q7
                                                       have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 (0 + qi1)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q11 q7) q10
                                                       have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                       have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                       have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                         (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                       have q21 := fun (q1 : ¬0 + qi1 = qi1) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz
                                                         (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                       exact Classical.byContradiction q21)
theorem add_comm_pt : X + Y = Y + X := by (suffices q0 : ∀ (x y : Scale.R g), x + y = y + x from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                              have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                              have q3 := Joint.rep_eq _ (Joint.rep_add _ q1 q2) (Joint.rep_add _ q2 q1)
                                              have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                              exact Iff.mpr q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2
                                                     have q3 := @Scale.instIsStrictOrderedRingR g
                                                     let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                     have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 qi1 _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.aj _ _ _ _))
                                                       (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) q7
                                                     have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + qi2) (qi2 + qi1)) => Cash.Proof.certify _ _ _ _ q8 q2
                                                     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                       (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 qi1 _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.aj _ _ _ _)) q7) q7
                                                     have q12 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi2 + qi1) (qi1 + qi2)) => Cash.Proof.certify _ _ _ _ q11 q10
                                                     have q14 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                     have q15 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q14
                                                     have q17 := fun (q13 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q16 := (Cash.Proof.hadd _ _ _ _ _ q13 q15 (@Cash.Proof.azl
                                                       (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q16 :)
                                                     have q20 := fun (q1 : ¬qi1 + qi2 = qi2 + qi1) => have q18 := (Or.resolve_left (Or.imp q9 q12 (Cash.Proof.neCases _ _ _ q1)) q17 :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q18
                                                       (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q19 :)
                                                     exact Classical.byContradiction q20)

@[simp] theorem zero_smul_pt : (0 : g.R) • X = 0 := by (suffices q0 : ∀ (x y : Scale.R g), max 0 0 * x = 0 from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                           exact Iff.mpr (@Joint.rep_eq g A V X X _ _ _ _ _ (@Joint.rep_smul g _ _ _ _ _ _ _ X X _ _ X _ (@Joint.rep_X g _ _ _ _ _ _ _ X X _)) (@Joint.rep_zero g A V X X _))
                                                             (@Joint.last _ A V X X (joint X X) _ q3)); intro _ _); 
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 _
                                                                let q2 : (Scale.R g) := max 0 0
                                                                let q3 := q2 * qi1
                                                                have q5 := @Scale.instIsStrictOrderedRingR g
                                                                let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                have q7 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q7) rfl
                                                                have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q8
                                                                let q10 := Cash.Proof.pre q2 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                have q11 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.azl _ _ _)
                                                                have q13 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q12 q4
                                                                have q16 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ q9 (@Cash.Proof.normNeg _ _ _ _ _
                                                                  (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q14
                                                                let q19 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                                                have q21 := And.left (@Cash.Rules.max_rule (Scale.R g) q6 0 0)
                                                                have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normNeg _ _ _ _ _
                                                                  (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q21
                                                                have q23 := @Cash.Proof.cLeaf (Scale.R g) q6 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) (@Cash.Proof.normNeg _ _ q2 _ q20 (@Cash.Proof.normAtom (Scale.R g) q6 q2) q23) (@Cash.Proof.azl
                                                                  (Scale.R g) q6 q20)
                                                                have q31 := fun (q28 : @Eq (Scale.R g) (max 0 0) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q28
                                                                have q32 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 0 0)
                                                                have q37 := @Cash.Proof.cLeaf (Scale.R g) q6 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q39 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) => have q35 := (fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) =>
                                                                  Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q20 _ _ q33 q27 (@Cash.Proof.cLeaf _ _ q19 _ _ rfl)) :); have q36 := (Or.resolve_left (Or.imp q31 q31 (And.right q32)) q35 :);
                                                                  (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q27 q37) :)
                                                                have q41 := fun (q17 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => have q26 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.ge q20) =>
                                                                  have q24 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q22 q18 q23) q8 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q17 q11) :) :);
                                                                  (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q26 q39 :)
                                                                have q44 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q10) rfl
                                                                have q50 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) => have q48 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.ge q20) =>
                                                                  have q46 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heq _ _ _ q20 q22 q43 q23) q8) q45 :); (Cash.Proof.hfalse
                                                                  (Cash.Proof.hadd _ _ _ _ _ q46 q42 q44) :) :); (Or.elim (@Cash.Proof.branchWeak _ _ q20 _ q37) q48 q39 :)
                                                                have q52 := fun (q1 : ¬q3 = 0) => Or.elim (Or.imp q13 q16 (Cash.Proof.neCases _ _ _ q1)) q41 q50
                                                                exact Classical.byContradiction q52)
@[simp] theorem one_smul_pt : (1 : g.R) • X = X := by (suffices q0 : ∀ (x y : Scale.R g), max 1 0 * x = x from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                          exact Iff.mpr (@Joint.rep_eq g A V X X _ _ X _ _ (@Joint.rep_smul g _ _ _ _ _ _ _ X X _ _ X _ (@Joint.rep_X g _ _ _ _ _ _ _ X X _)) (@Joint.rep_X g _ _ _ _ _ _ _ X X _))
                                                            (@Joint.last _ A V X X (joint X X) _ q3)); intro _ _); 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 _
                                                               let q2 : (Scale.R g) := max 1 0
                                                               let q3 := q2 * qi1
                                                               have q5 := @Scale.instIsStrictOrderedRingR g
                                                               let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                               let q7 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                               have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q8
                                                               let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                               have q11 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q6) q9 q11
                                                               have q14 := fun (q4 : @Eq (Scale.R g) (max 1 0) 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q4
                                                               have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q6) q9 (@Cash.Proof.azl (Scale.R g) q6 q10)
                                                               have q18 := fun (q15 : @Eq (Scale.R g) (max 1 0) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q15
                                                               have q19 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 1 0)
                                                               have q21 := And.left (@Cash.Rules.max_rule (Scale.R g) q6 1 0)
                                                               have q22 := @Cash.Proof.cLeaf (Scale.R g) q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q6) q22
                                                               have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q23 (@Cash.Proof.ajs _ _ _ _)
                                                               have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q21
                                                               have q26 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Scale.R g) q6 (⟨1, 0, 0⟩) rfl) q25 (@Cash.Proof.right0 _ _ _ _ _ _ _ q22 (@Cash.Proof.azl _ _ _))
                                                               have q27 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q29 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q26 q27 :); (Cash.Proof.hfalse q28 :)
                                                               have q30 := Or.resolve_right (Or.imp q14 q18 (And.right q19)) q29
                                                               let q31 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q31) rfl
                                                               have q33 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q31)
                                                               have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                                               let q35 := Cash.Proof.pre q2 1 q31
                                                               let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                                               have q37 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q36
                                                               have q38 := Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q37)
                                                               have q40 := @Cash.Proof.cLeaf (Scale.R g) q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                               have q42 := @Cash.Proof.normMul (Scale.R g) _ q2 qi1 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (@Cash.Proof.normAtom
                                                                 (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q41
                                                               have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) (Cash.Proof.normNeg _ _ _ q42 q40) q37
                                                               have q44 := fun (q39 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 qi1) => Cash.Proof.certify _ _ _ _ q43 q39
                                                               have q46 := @Cash.Proof.cLeaf (Scale.R g) q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q46
                                                               have q48 := Cash.Proof.normSub _ _ _ _ _ q42 q47 (@Cash.Proof.ajs _ _ _ _)
                                                               have q49 := fun (q45 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q3) => Cash.Proof.certify _ _ _ _ q48 q45
                                                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q31) rfl
                                                               have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q35) (@Eq.refl Bool true)
                                                               have q53 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                               have q54 := Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q53)
                                                               have q56 := fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q36)) => have q55 := (Cash.Proof.hadd _ _ _ _ _ q50 q54
                                                                 (@Cash.Proof.both _ _ _ q36 _ _ _ _ _ q46 (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q55 :)
                                                               have q59 := fun (q1 : ¬q3 = qi1) => have q57 := (Or.resolve_left (Or.imp q44 q49 (Cash.Proof.neCases _ _ _ q1)) q56 :); have q58 := (Cash.Proof.hadd _ _ _ _ _ q38 q57
                                                                 (@Cash.Proof.both _ _ _ q36 _ _ _ _ _ q46 (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q58 :)
                                                               exact Classical.byContradiction q59)
@[simp] theorem smul_zero_pt (a : g.R) : a • (0 : V.Pt) = 0 := by (suffices q0 : ∀ (x y : Scale.R g), max a 0 * 0 = 0 from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                                      exact Iff.mpr (@Joint.rep_eq g A V _ _ _ _ _ _ _ (@Joint.rep_smul g _ _ _ _ _ _ _ _ _ _ a _ _ (@Joint.rep_zero g A V _ _ _)) (@Joint.rep_zero g A V _ _ _))
                                                                        (@Joint.last _ A V 0 0 (joint 0 0) _ q3)); intro _ _); 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := max a 0 * 0
                                                                                    have q4 := @Scale.instIsStrictOrderedRingR g
                                                                                    let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                                    have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (max a 0)) (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.mzr _ _ _)
                                                                                    have q7 := Cash.Proof.normNeg _ _ _ q6 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                    have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) q7 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                    have q9 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 0) => Cash.Proof.certify _ _ _ _ q8 q3
                                                                                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ q6 q11 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                    have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q2) => Cash.Proof.certify _ _ _ _ q12 q10
                                                                                    have q15 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q15
                                                                                    have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                                                      (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                                                    have q21 := fun (q1 : ¬q2 = 0) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :);
                                                                                      have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                                    exact Classical.byContradiction q21)
theorem smul_add_pt (a : g.R) : a • (X + Y) = a • X + a • Y := by (suffices q0 : ∀ (x y : Scale.R g), max a 0 * (x + y) = max a 0 * x + max a 0 * y from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                      have q3 := Joint.rep_add _ (Joint.rep_smul _ a q1) (Joint.rep_smul _ a q2)
                                                                      have q4 := Joint.rep_eq _ (Joint.rep_smul _ a (Joint.rep_add _ q1 q2)) q3
                                                                      have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                      exact Iff.mpr q4 (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
                                                                            (set_option backward.isDefEq.respectTransparency false in
                                                                             rename_i qi1 qi2
                                                                             let q2 := max a 0 * (qi1 + qi2)
                                                                             let q3 := max a 0 * qi1 + max a 0 * qi2
                                                                             have q5 := @Scale.instIsStrictOrderedRingR g
                                                                             let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                             have q7 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                             have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max a 0) _ _ _ 1 q7) rfl
                                                                             have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max a 0)) (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q8
                                                                             have q10 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                             have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max a 0) _ _ _ 1 q10) rfl
                                                                             have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max a 0)) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q11
                                                                             have q13 := Cash.Proof.normAdd _ _ _ _ _ q9 q12 (@Cash.Proof.aj _ _ _ _)
                                                                             have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max a 0)) (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom
                                                                               (Scale.R g) q6 qi1) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q11 q8 (@Cash.Proof.ajs _ _ _ _))
                                                                             have q15 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (max a 0) 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q16 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (max a 0) 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                             have q18 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q14 q17) q17
                                                                             have q19 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q18 q4
                                                                             have q22 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q14
                                                                               (@Cash.Proof.normNeg _ _ q3 _ _ q13 q17) q17) q20
                                                                             have q24 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                             have q25 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q24
                                                                             have q27 := fun (q23 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q23 q25 (@Cash.Proof.azl
                                                                               (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q26 :)
                                                                             have q30 := fun (q1 : ¬q2 = q3) => have q28 := (Or.resolve_left (Or.imp q19 q22 (Cash.Proof.neCases _ _ _ q1)) q27 :); have q29 := (Cash.Proof.hadd _ _ _ _ _ q28
                                                                               (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                                                                             exact Classical.byContradiction q30)
@[simp] theorem shift_zero : X.shift 0 = X := by (suffices q0 : ∀ (x y : Scale.R g), x + 0 = x from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                     have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                     exact Iff.mpr (Joint.rep_eq _ (Joint.rep_shift _ 0 q1) q1) (@Joint.last _ A V X X (joint X X) _ q4)); intro _ _); 
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 _
                                                          have q3 := @Scale.instIsStrictOrderedRingR g
                                                          let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                          have q5 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                          have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normZero (Scale.R g) q4) q5
                                                          have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (Cash.Proof.normNeg _ _ _ q6 q7) q7
                                                          have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + 0) qi1) => Cash.Proof.certify _ _ _ _ q8 q2
                                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q7
                                                          have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 (qi1 + 0)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q11 q7) q10
                                                          have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                          have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16 (@Cash.Proof.azl
                                                            (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                          have q21 := fun (q1 : ¬qi1 + 0 = qi1) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz
                                                            (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                          exact Classical.byContradiction q21)
@[simp] theorem zero_shift (a : g.R) : (0 : V.Pt).shift a = V.const a := by (suffices q0 : ∀ (x y : Scale.R g), 0 + a = a from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                have q1 := Joint.rep_shift _ a (@Joint.rep_zero g A V 0 0 (joint 0 0))
                                                                                have q2 := @Joint.rep_const g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair 0 0 (joint 0 0) a
                                                                                have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                                exact Iff.mpr (Joint.rep_eq _ q1 q2) (@Joint.last _ A V 0 0 (joint 0 0) _ q5)); intro _ _); 
                                                                                             (set_option backward.isDefEq.respectTransparency false in
                                                                                              have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                              let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                              have q5 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                              have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.normAtom (Scale.R g) q4 a) q5
                                                                                              have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                              have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (Cash.Proof.normNeg _ _ _ q6 q7) q7
                                                                                              have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (0 + a) a) => Cash.Proof.certify _ _ _ _ q8 q2
                                                                                              have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q7
                                                                                              have q13 := fun (q10 : Cash.Proof.cmp Cash.Proof.Kind.gt a (0 + a)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q6 q11 q7) q10
                                                                                              have q15 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                              have q16 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q15
                                                                                              have q18 := fun (q14 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q17 := (Cash.Proof.hadd _ _ _ _ _ q14 q16
                                                                                                (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                                                              have q21 := fun (q1 : ¬0 + a = a) => have q19 := (Or.resolve_left (Or.imp q9 q13 (Cash.Proof.neCases _ _ _ q1)) q18 :);
                                                                                                have q20 := (Cash.Proof.hadd _ _ _ _ _ q19 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :);
                                                                                                (Cash.Proof.hfalse q20 :)
                                                                                              exact Classical.byContradiction q21)
@[simp] theorem shift_shift (a b : g.R) : (X.shift a).shift b = X.shift (a+b) := by (suffices q0 : ∀ (x y : Scale.R g), x + a + b = x + (a + b) from (by
                                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                                        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                                        have q2 := Joint.rep_eq _ (Joint.rep_shift _ b (Joint.rep_shift _ a q1)) (Joint.rep_shift _ (a + b) q1)
                                                                                        have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                                        exact Iff.mpr q2 (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                                            (set_option backward.isDefEq.respectTransparency false in
                                                                                             rename_i qi1 _
                                                                                             have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                             let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                             have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a)
                                                                                               (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q4 b) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
                                                                                               (@Cash.Proof.aj _ _ _ _))
                                                                                             have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                                             have q9 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                                             have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 _ _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAdd _ _ a b _ _ _
                                                                                               (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.ajs _ _ _ _))
                                                                                               (@Cash.Proof.normNeg _ q4 _ _ _ q5 q10) q10
                                                                                             have q12 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + a + b) (qi1 + (a + b))) => Cash.Proof.certify _ _ _ _ q11 q2
                                                                                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi1 _ _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAdd _ _ a b _ _ _
                                                                                               (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom (Scale.R g) q4 b) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.ajs _ _ _ _)) q10
                                                                                             have q16 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + (a + b)) (qi1 + a + b)) => Cash.Proof.certify _ _ _ _
                                                                                               (Cash.Proof.normSub _ _ _ _ _ q5 q14 q10) q13
                                                                                             have q18 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                             have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q18
                                                                                             have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19
                                                                                               (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                                             have q24 := fun (q1 : ¬qi1 + a + b = qi1 + (a + b)) => have q22 := (Or.resolve_left (Or.imp q12 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :);
                                                                                               have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :);
                                                                                               (Cash.Proof.hfalse q23 :)
                                                                                             exact Classical.byContradiction q24)
@[simp] theorem shift_neg_shift (a : g.R) : (X.shift a).shift (-a) = X := by (suffices q0 : ∀ (x y : Scale.R g), x + a + -a = x from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                                 have q2 := Joint.rep_eq _ (Joint.rep_shift _ (-a) (Joint.rep_shift _ a q1)) q1
                                                                                 have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                                 exact Iff.mpr q2 (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                                      rename_i qi1 _
                                                                                      let q2 := qi1 + a + -a
                                                                                      have q4 := @Scale.instIsStrictOrderedRingR g
                                                                                      let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                                      have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q7 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) q7
                                                                                      have q9 := @Cash.Proof.azl (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                      have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom _ _ a)
                                                                                        (@Cash.Proof.ajs _ _ _ _)) q8 (Cash.Proof.left0 _ _ _ _ _ q7 q9)
                                                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (Cash.Proof.normNeg _ _ _ q10 q6) q6
                                                                                      have q12 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 qi1) => Cash.Proof.certify _ _ _ _ q11 q3
                                                                                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q6
                                                                                      have q16 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q14 q6) q13
                                                                                      have q18 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                      have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q18
                                                                                      have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19
                                                                                        (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                                      have q24 := fun (q1 : ¬q2 = qi1) => have q22 := (Or.resolve_left (Or.imp q12 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :);
                                                                                        have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                                                                      exact Classical.byContradiction q24)
theorem shift_add (a : g.R) : X.shift a + Y = (X + Y).shift a := by (suffices q0 : ∀ (x y : Scale.R g), x + a + y = x + y + a from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                        have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                        have q3 := Joint.rep_eq _ (Joint.rep_add _ (Joint.rep_shift _ a q1) q2) (Joint.rep_shift _ a (Joint.rep_add _ q1 q2))
                                                                        have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                                        exact Iff.mpr q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1 qi2
                                                                               have q3 := @Scale.instIsStrictOrderedRingR g
                                                                               let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                               have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a)
                                                                                 (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q4 qi2) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                                               have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                               have q9 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                               have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1)
                                                                                 (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                                                 (@Cash.Proof.aj _ _ _ _))) (@Cash.Proof.normNeg _ q4 _ _ _ q5 q10) q10
                                                                               have q12 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + a + qi2) (qi1 + qi2 + a)) => Cash.Proof.certify _ _ _ _ q11 q2
                                                                               have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1)
                                                                                 (@Cash.Proof.normAtom (Scale.R g) q4 qi2) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                                                 (@Cash.Proof.aj _ _ _ _))) q10
                                                                               have q16 := fun (q13 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + qi2 + a) (qi1 + a + qi2)) => Cash.Proof.certify _ _ _ _
                                                                                 (Cash.Proof.normSub _ _ _ _ _ q5 q14 q10) q13
                                                                               have q18 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                               have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q18
                                                                               have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19 (@Cash.Proof.azl
                                                                                 (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                               have q24 := fun (q1 : ¬qi1 + a + qi2 = qi1 + qi2 + a) => have q22 := (Or.resolve_left (Or.imp q12 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :);
                                                                                 have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                                                               exact Classical.byContradiction q24)

set_option maxHeartbeats 4000000 in
theorem seg_eq {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : X.seg Y t = (1-t) • X + t • Y :=
  by (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max t 0) 1) * x + min (max t 0) 1 * y = max (1 - t) 0 * x + max t 0 * y from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.rep_add _ (Joint.rep_smul _ (1 - t) q1) (Joint.rep_smul _ t q2)
         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
         exact Iff.mpr (Joint.rep_eq _ (Joint.rep_seg _ t q1 q2) q3) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := max t 0
                let q3 := min q2 1
                let q4 := (1 - q3) * qi1 + q3 * qi2
                let q5 := 1 - t
                let q6 := max q5 0
                let q7 := q6 * qi1 + q2 * qi2
                have q9 := @Scale.instIsStrictOrderedRingR g
                let q10 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
                let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
                have q12 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
                have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q6) (@Cash.Proof.normAtom (Scale.R g) q10 qi1) q13
                let q15 := Cash.Proof.pre q2 1 Cash.Proof.eps
                have q16 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q15)
                have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q2) (@Cash.Proof.normAtom (Scale.R g) q10 qi2) q17
                have q19 := Cash.Proof.normAdd _ _ _ _ _ q14 q18 (@Cash.Proof.aj _ _ _ _)
                let q20 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q20) rfl
                have q22 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q20)
                have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                let q25 := Cash.Proof.pre q3 1 q20
                let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                have q27 := Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@Cash.Proof.aj (Scale.R g) q10 q24 q26)
                let q28 := Cash.Proof.pre q3 1 Cash.Proof.eps
                have q29 := @Cash.Proof.cLeaf (Scale.R g) q10 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q29
                let q31 : (Scale.R g) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q10) q30 (@Cash.Proof.aj (Scale.R g) q10 q31 q32)
                have q34 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom (Scale.R g) q10 qi1) q27
                let q35 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                have q36 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q35)
                have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) (@Cash.Proof.normAtom (Scale.R g) q10 qi2) q37
                have q39 := Cash.Proof.normAdd _ _ _ _ _ q34 q38 (@Cash.Proof.left1 _ _ q24 q26 _ _ _ (@Cash.Proof.aj _ _ q26 _) (@Cash.Proof.aj _ _ q24 _))
                have q40 := @Cash.Proof.cLeaf (Scale.R g) q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q41 := @Cash.Proof.cLeaf (Scale.R g) q10 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q42 := Cash.Proof.pre q3 1 q35
                have q43 := @Cash.Proof.cLeaf (Scale.R g) q10 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q44 := Cash.Proof.both _ _ _ _ _ _ _ q41 q43 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q45 := Cash.Proof.both _ _ _ _ _ _ _ q40 q44 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q46 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q39 q45) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)
                  (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                have q47 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q7) => Cash.Proof.certify _ _ _ _ q46 q8
                let q49 := Cash.Proof.pre qi1 1 q11
                have q50 := @Cash.Proof.cLeaf (Scale.R g) q10 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q51 := Cash.Proof.pre qi2 1 q15
                have q52 := @Cash.Proof.cLeaf (Scale.R g) q10 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q53 := Cash.Proof.both _ _ _ _ _ _ _ q50 q52 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                let q57 := Cash.Proof.node q54 q26
                let q58 := Cash.Proof.node q56 q55
                have q59 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q26 q54) (@Cash.Proof.ajs (Scale.R g) q10 q55 q56) (@Cash.Proof.aj (Scale.R g) q10 q57 q58)
                let q60 := Cash.Proof.node q57 q58
                have q61 := Cash.Proof.left1 _ _ _ _ _ q59 (@Cash.Proof.aj (Scale.R g) q10 q24 q60)
                have q62 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q19 q53) q61
                have q63 := fun (q48 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q4) => Cash.Proof.certify _ _ _ _ q62 q48
                let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                let q68 := Cash.Proof.node q66 q67
                let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                let q71 := Cash.Proof.node q69 q70
                let q72 := Cash.Proof.node q68 q71
                have q75 := fun (q73 : min q2 1 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q32 _ (@Cash.Proof.normAtom (Scale.R g) q10 q2) q30 (@Cash.Proof.ajs _ _ _ q32)) q73
                have q78 := fun (q76 : min q2 1 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q76
                have q79 := And.right (@Cash.Rules.min_rule (Scale.R g) q10 q2 1)
                let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                let q82 := Cash.Proof.node q32 q81
                let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                have q85 := @Cash.Proof.cLeaf (Scale.R g) q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q86 := @Cash.Proof.cLeaf (Scale.R g) q10 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q87 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                let q92 := Cash.Proof.node q32 q91
                let q93 := Cash.Proof.node q31 q92
                have q94 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 t 0)
                let q95 := Cash.Proof.pre t 1 Cash.Proof.eps
                have q96 := @Cash.Proof.cLeaf (Scale.R g) q10 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 t) q96
                let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q95
                have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q2) q97 (@Cash.Proof.ajs (Scale.R g) q10 q81 q98)
                have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 q94
                have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q15) rfl
                have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj _ _ _ _)
                have q104 := @Cash.Proof.cLeaf (Scale.R g) q10 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q105 := Cash.Proof.both _ _ _ _ _ _ _ q85 q104 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q106 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ t q31 q98 _ (@Cash.Proof.normOne (Scale.R g) q10) q97 (@Cash.Proof.aj _ _ q31 q98)) q105
                let q107 : (Scale.R g) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
                let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                let q109 := Cash.Proof.node q107 q108
                have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q6) q106 (@Cash.Proof.ajs (Scale.R g) q10 q84 q109)
                have q111 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q5 0)
                have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 q111
                have q114 := Cash.Proof.right1 _ _ _ _ _ q104 (@Cash.Proof.azr (Scale.R g) q10 q107)
                have q115 := @Cash.Proof.cLeaf (Scale.R g) q10 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q116 := Cash.Proof.right1 _ _ _ _ _ q115 (@Cash.Proof.azr (Scale.R g) q10 q84)
                let q117 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                have q118 := Cash.Proof.right1 _ _ _ _ _ q116 (@Cash.Proof.aj (Scale.R g) q10 q117 q84)
                let q119 := Cash.Proof.node q117 q84
                have q120 := Cash.Proof.both _ _ _ _ _ _ _ q114 q118 (@Cash.Proof.aj (Scale.R g) q10 q107 q119)
                have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                have q123 := Cash.Proof.mulL _ _ _ _ _ _ q23 q122 (@Cash.Proof.ajs (Scale.R g) q10 q26 q54)
                let q124 := Cash.Proof.node q24 q57
                have q125 := @Cash.Proof.mulL (Scale.R g) _ q31 q92 q24 q24 q57 q124 q21 q123 (@Cash.Proof.aj (Scale.R g) q10 q24 q57)
                have q127 := @Cash.Proof.cLeaf (Scale.R g) q10 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q128 := @Cash.Proof.both (Scale.R g) _ q56 q55 q69 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q127 q43 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q129 := @Cash.Proof.right1 (Scale.R g) _ q68 q71 q58 Cash.Proof.z q68 q128 (@Cash.Proof.azr (Scale.R g) q10 q68)
                let q130 := Cash.Proof.node q65 q68
                have q131 := @Cash.Proof.right1 (Scale.R g) _ q65 q72 q58 q68 q130 q129 (@Cash.Proof.aj (Scale.R g) q10 q65 q68)
                have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                have q134 := @Cash.Proof.mulL (Scale.R g) _ q117 q133 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q55 q56 q58 q37 q132 (@Cash.Proof.ajs (Scale.R g) q10 q55 q56)
                have q136 := @Cash.Proof.cLeaf (Scale.R g) q10 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q137 := Cash.Proof.both _ _ _ _ _ _ _ q136 q41 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q138 := Cash.Proof.both _ _ _ _ _ _ _ q40 q137 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                let q142 := Cash.Proof.node q107 q119
                have q145 := fun (q143 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ t q2 q108 q133 _ (@Cash.Proof.normAtom (Scale.R g) q10 t) (@Cash.Proof.normNeg _ _ q2 q81 q133
                  (@Cash.Proof.normAtom (Scale.R g) q10 q2) q115) (@Cash.Proof.aj _ _ q108 q133)) q143
                have q147 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q2) q115
                have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q147 (@Cash.Proof.azl (Scale.R g) q10 q133)
                have q150 := fun (q146 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q148 q146
                have q151 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 t 0)
                let q153 := Cash.Proof.node q108 q133
                have q156 := fun (q154 : max q5 0 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q5 q6 _ q91 _ (@Cash.Proof.normSub _ _ _ t q31 q98 _ (@Cash.Proof.normOne (Scale.R g) q10) q97
                  (@Cash.Proof.aj _ _ q31 q98)) (@Cash.Proof.normNeg _ _ q6 q84 q91 (@Cash.Proof.normAtom (Scale.R g) q10 q6) (@Cash.Proof.cLeaf _ _ q11 _ _ (@Eq.refl Bool true))) (@Cash.Proof.aj _ _ _ q91)) q154
                have q158 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q159 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q6) q158
                have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q159 (@Cash.Proof.azl (Scale.R g) q10 q91)
                have q162 := fun (q157 : max q5 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q160 q157
                have q163 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q5 0)
                have q170 := @Cash.Proof.cLeaf (Scale.R g) q10 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q171 := Cash.Proof.both _ _ _ _ _ _ _ q96 q170 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q175 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 t) q175 (@Cash.Proof.azr (Scale.R g) q10 q108)
                have q177 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q176 h
                have q186 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q6) q175 (@Cash.Proof.azr (Scale.R g) q10 q84)
                have q187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q186 (And.left q163)
                have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q49) rfl
                have q190 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (And.left q79)
                have q192 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q194 := @Cash.Proof.right1 (Scale.R g) _ q66 q67 q26 Cash.Proof.z q66 q41 (@Cash.Proof.azr (Scale.R g) q10 q66)
                let q195 := Cash.Proof.node q66 q71
                have q196 := @Cash.Proof.right0 (Scale.R g) _ q68 q71 q26 q66 q195 q194 (@Cash.Proof.aj (Scale.R g) q10 q66 q71)
                have q197 := Cash.Proof.both _ _ _ _ _ _ _ q40 q196 (@Cash.Proof.azl (Scale.R g) q10 q195)
                have q198 := Cash.Proof.right1 _ _ _ _ _ q128 (@Cash.Proof.azr (Scale.R g) q10 q66)
                let q205 := Cash.Proof.node q31 q32
                have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q35) rfl
                have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                have q210 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q70
                have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q35) rfl
                have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
                have q214 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q55
                have q217 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q2) q30 (@Cash.Proof.ajs (Scale.R g) q10 q81 q32)
                have q218 := And.left (@Cash.Rules.min_rule (Scale.R g) q10 q2 1)
                have q219 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q217 q218
                have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q222 := Cash.Proof.mulL _ _ _ _ _ _ q221 q101 (@Cash.Proof.aj (Scale.R g) q10 q107 q117)
                have q223 := @Cash.Proof.left0 (Scale.R g) _ q32 q81 q117 Cash.Proof.z q81 q86 (@Cash.Proof.azl (Scale.R g) q10 q81)
                have q224 := @Cash.Proof.both (Scale.R g) _ q31 q82 q107 q117 Cash.Proof.z q81 q81 q85 q223 (@Cash.Proof.azl (Scale.R g) q10 q81)
                have q225 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 0⟩) rfl) q219 (@Cash.Proof.aj (Scale.R g) q10 q31 q82)
                have q231 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q108 q107) q86 (@Cash.Proof.azr (Scale.R g) q10 q109)
                have q234 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q95)
                have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q234 rfl
                have q236 := Cash.Proof.mulL _ _ _ _ _ _ q208 q235 (@Cash.Proof.aj _ _ _ _)
                let q238 := Cash.Proof.pre qi2 1 q95
                have q239 := @Cash.Proof.ajs (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q238) q65
                have q240 := @Cash.Proof.right0 (Scale.R g) _ q69 q70 q56 Cash.Proof.z q70 q127 (@Cash.Proof.azl (Scale.R g) q10 q70)
                let q241 := Cash.Proof.node q68 q70
                have q242 := @Cash.Proof.right1 (Scale.R g) _ q68 q71 q56 q70 q241 q240 (@Cash.Proof.aj (Scale.R g) q10 q68 q70)
                have q243 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ q238)) q241
                have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                have q245 := Cash.Proof.mulL _ _ _ _ _ _ q244 q132 (@Cash.Proof.aj _ _ _ q56)
                have q261 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q65 q72)) => have q203 := (fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) => have q113 := (Cash.Proof.hadd _ _ _ _ _
                  (Cash.Proof.heqMul _ _ _ q80 q103) q112 (@Cash.Proof.right1 _ _ q109 q84 _ _ _ (@Cash.Proof.left1 _ _ _ _ q84 _ _ (@Cash.Proof.ajs _ _ _ q84) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q109 _)) :);
                  have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q100 q113 q120 :); have q135 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q80 q103) q134 :); have q140 := (fun
                  (q90 : Cash.Proof.Holds Cash.Proof.Kind.ge q93) => have q126 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q90 q121 q89) q125 :); have q139 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q126
                  (Cash.Proof.hadd _ _ _ _ _ q135 q64 q131) q138 :); (Cash.Proof.hfalse q139 :) :); have q178 := (Cash.Proof.hadd _ _ _ _ _ q80 q177 (@Cash.Proof.ajs (Scale.R g) q10 q82 q108) :); have q184 := (fun
                  (q83 : Cash.Proof.Holds Cash.Proof.Kind.gt q84) => have q166 := (fun (q164 : Cash.Proof.Holds Cash.Proof.Kind.eq q91) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q164 q83 q87) :); have q167 := (Or.resolve_right
                  (Or.imp q156 q162 (And.right q163)) q166 :); have q182 := (fun (q141 : Cash.Proof.Holds Cash.Proof.Kind.gt q142) => have q168 := (Cash.Proof.hadd _ _ _ _ _ q141 q80 (@Cash.Proof.left1 _ _ q107 q119 q82 _ _
                  (@Cash.Proof.both _ _ q117 q84 q32 q81 _ _ _ q29 (@Cash.Proof.aj _ _ q84 q81) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q107 _)) :); have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q168
                  (@Cash.Proof.both _ _ _ q91 q107 _ q98 q81 _ (@Cash.Proof.left0 _ _ q31 q98 q107 _ q98 q85 (@Cash.Proof.azl _ _ q98)) (@Cash.Proof.right0 _ _ q84 q81 q91 _ q81 q87 (@Cash.Proof.azl _ _ q81))
                  (@Cash.Proof.aj _ _ q98 q81)) :); have q173 := (fun (q152 : Cash.Proof.Holds Cash.Proof.Kind.eq q153) => have q172 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q152 q169 q171 :); (Cash.Proof.hfalse q172 :) :);
                  have q174 := (Or.resolve_left (Or.imp q145 q150 (And.right q151)) q173 :); have q179 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q141 q178 (@Cash.Proof.both _ _ q107 q119 q108 q82 q109 _ _ (@Cash.Proof.aj _ _ q107 q108)
                  (@Cash.Proof.both _ _ q117 q84 q32 q81 _ _ _ q29 (@Cash.Proof.aj _ _ q84 q81) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q109 _)) :); have q180 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q179
                  (@Cash.Proof.both _ _ _ q91 q109 _ _ q81 q81 q105 (@Cash.Proof.right0 _ _ q84 q81 q91 _ q81 q87 (@Cash.Proof.azl _ _ q81)) (@Cash.Proof.azl _ _ q81)) :);
                  have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q174 q180 q170 :); (Cash.Proof.hfalse q181 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q89) q140 q182 :) :); have q201 := (fun
                  (q185 : Cash.Proof.Holds Cash.Proof.Kind.ge q91) => have q188 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q187 q185 q158) q13 :); have q191 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q185 q121
                  (@Cash.Proof.right1 _ _ q107 q119 q91 q117 _ (@Cash.Proof.right1 _ _ q117 q84 q91 _ q117 q87 (@Cash.Proof.azr _ _ q117)) (@Cash.Proof.aj _ _ q107 q117)) :); have q193 := (Cash.Proof.heqMul _ _ _
                  (Cash.Proof.heq _ _ q190 q191 q192) q27 :); have q199 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q135 (Cash.Proof.hadd _ _ _ _ _ q193 q64 q197) q198 :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                  (Cash.Proof.heqMul _ _ _ q188 q189) q199 q136 :); (Cash.Proof.hfalse q200 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q158) q184 q201 :) :); have q259 := (fun (q204 : Cash.Proof.Holds Cash.Proof.Kind.eq q205) =>
                  have q211 := (Cash.Proof.heqMul _ _ _ q204 (Cash.Proof.mulL _ _ _ _ _ _ q208 q209 q210) :); have q215 := (Cash.Proof.heqMul _ _ _ q211 (Cash.Proof.mulL _ _ _ _ _ _ q212 q213 q214) :);
                  have q216 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.heqMul _ _ q205 q24 _ q204 q27) q215 (@Cash.Proof.both _ _ q24 q26 _ q55 _ _ _ (@Cash.Proof.ajs _ _ q24 _) (@Cash.Proof.aj _ _ q26 q55) (@Cash.Proof.aj _ _ _ _)) :);
                  have q226 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q225 (Cash.Proof.heqMul _ _ _ q204 q222) q224 :); have q228 := (fun (q220 : Cash.Proof.Holds Cash.Proof.Kind.eq q133) =>
                  have q227 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q220 q226 q170 :); (Cash.Proof.hfalse q227 :) :); have q229 := (Or.resolve_right (Or.imp q145 q150 (And.right q151)) q228 :);
                  have q230 := (Cash.Proof.hadd _ _ _ _ _ q219 q229 (@Cash.Proof.right1 _ _ q108 q133 q82 q32 _ (@Cash.Proof.left1 _ _ q32 q81 q133 _ q32 q115 (@Cash.Proof.azr _ _ q32)) (@Cash.Proof.aj _ _ q108 q32)) :);
                  have q232 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q230 (Cash.Proof.heqMul _ _ _ q204 q222) q231 :); have q233 := (Cash.Proof.heq _ _ (@Cash.Proof.certify _ _ _ t _ _ (@Cash.Proof.normSub _ _ _ t q31 q98 _
                  (@Cash.Proof.normOne (Scale.R g) q10) q97 (@Cash.Proof.aj _ _ q31 q98)) k) q232 q105 :); have q237 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q216 (Cash.Proof.heqMul _ _ _ q233 q236) (@Cash.Proof.left0 _ _ _ _ _ _ _
                  (@Cash.Proof.both _ _ _ q24 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ q24 _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q246 := (Cash.Proof.hadd _ _ _ _ _
                  (Cash.Proof.heqMul _ _ _ q229 q245) q64 (Cash.Proof.both _ _ _ _ _ _ _ q239 q242 q243) :); have q247 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q237 q246 (@Cash.Proof.both _ _ _ _ _ q241 _ q66 q66
                  (@Cash.Proof.both _ _ q24 _ q65 _ _ _ _ q40 (@Cash.Proof.cLeaf _ _ q238 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.both _ _ q26 q55 q68 q70 q66 _ q66 q194 q43 (@Cash.Proof.azr
                  (Scale.R g) q10 q66)) (@Cash.Proof.azl _ _ q66)) :); have q249 := (fun (q206 : Cash.Proof.Holds Cash.Proof.Kind.ge q91) => have q207 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q187 q206 q158) q13 :);
                  have q248 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q207 q189) q247 q136 :); (Cash.Proof.hfalse q248 :) :); have q257 := (fun (q250 : Cash.Proof.Holds Cash.Proof.Kind.gt q84) =>
                  have q253 := (fun (q251 : Cash.Proof.Holds Cash.Proof.Kind.eq q91) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q251 q250 q87) :); have q254 := (Or.resolve_right (Or.imp q156 q162 (And.right q163)) q253 :);
                  have q255 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q230 (@Cash.Proof.hadd _ _ _ _ _ q84 q142 (Cash.Proof.heqMul _ _ _ q204 q222) q250 (@Cash.Proof.left1 _ _ q107 q117 q84 q119 q142 (@Cash.Proof.aj
                  (Scale.R g) q10 q117 q84) (@Cash.Proof.aj (Scale.R g) q10 q107 q119))) (@Cash.Proof.both _ _ q108 q32 q107 q119 q109 q84 _ (@Cash.Proof.ajs (Scale.R g) q10 q108 q107) (@Cash.Proof.right0 _ _ q117 q84 q32 _ q84 q86
                  (@Cash.Proof.azl _ _ q84)) (@Cash.Proof.aj _ _ q109 q84)) :); have q256 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q254 q255 (@Cash.Proof.both _ _ _ q91 q109 q84 _ _ _ q105 q87 (@Cash.Proof.azl
                  (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q256 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q87) q249 q257 :) :); (Or.elim (Or.imp q75 q78 (And.right q79)) q203 q259 :)
                have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q20) rfl
                have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q49) rfl
                have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q25) rfl
                have q273 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj (Scale.R g) q10 q66 q67)
                have q274 := @Cash.Proof.mulL (Scale.R g) _ q24 q57 q107 q65 q68 q130 q270 q273 (@Cash.Proof.aj (Scale.R g) q10 q65 q68)
                have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q51) (@Eq.refl Bool true)
                have q276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
                have q277 := @Cash.Proof.mulL (Scale.R g) _ q56 q55 q107 q69 q70 q71 q275 q276 (@Cash.Proof.aj (Scale.R g) q10 q69 q70)
                have q279 := @Cash.Proof.cLeaf (Scale.R g) q10 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q280 := Cash.Proof.both _ _ _ _ _ _ _ q52 q279 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q281 := @Cash.Proof.right1 (Scale.R g) _ q57 q58 q71 Cash.Proof.z q57 q280 (@Cash.Proof.azr (Scale.R g) q10 q57)
                have q282 := @Cash.Proof.right1 (Scale.R g) _ q24 q60 q71 q57 q124 q281 (@Cash.Proof.aj (Scale.R g) q10 q24 q57)
                have q284 := @Cash.Proof.cLeaf (Scale.R g) q10 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q285 := @Cash.Proof.cLeaf (Scale.R g) q10 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q286 := Cash.Proof.both _ _ _ _ _ _ _ q50 q285 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q287 := @Cash.Proof.both (Scale.R g) _ q65 q68 q24 q57 Cash.Proof.z Cash.Proof.z Cash.Proof.z q284 q286 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q15) rfl
                have q294 := Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@Cash.Proof.aj (Scale.R g) q10 q32 q81)
                have q295 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q95)
                have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q295 rfl
                have q297 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q95)
                have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q297 rfl
                let q299 := Cash.Proof.pre q3 1 q95
                let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ q299
                let q301 := Cash.Proof.pre q2 1 q95
                let q302 := Cash.Proof.leaf ⟨0, 1, 0⟩ q301
                have q303 := Cash.Proof.mulL _ _ _ _ _ _ q296 q298 (@Cash.Proof.ajs (Scale.R g) q10 q300 q302)
                let q304 := Cash.Proof.node q302 q300
                have q305 := Cash.Proof.mulR _ _ _ _ _ _ q294 q303 (@Cash.Proof.ajs (Scale.R g) q10 q82 q304)
                have q306 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ t q31 q98 _ (@Cash.Proof.normOne (Scale.R g) q10) q97 (@Cash.Proof.aj _ _ q31 q98)) k
                have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q95) rfl
                have q313 := Cash.Proof.mulR _ _ _ _ _ _ q311 q312 (@Cash.Proof.aj (Scale.R g) q10 q31 q98)
                have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                have q315 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
                have q316 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                let q317 := Cash.Proof.pre t 2 Cash.Proof.eps
                let q318 := Cash.Proof.leaf ⟨1, 0, 0⟩ q317
                have q319 := Cash.Proof.mulR _ _ _ _ _ _ q314 q316 (@Cash.Proof.ajs (Scale.R g) q10 q98 q318)
                have q320 := @Cash.Proof.aLeaf (Scale.R g) q10 q95 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                have q321 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q31 q318) q320 (@Cash.Proof.aj _ _ _ _)
                have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q11) rfl
                have q323 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q95)
                have q324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q323 rfl
                let q325 := Cash.Proof.pre q6 1 q95
                let q326 := Cash.Proof.leaf ⟨1, 0, 0⟩ q325
                have q327 := Cash.Proof.mulL _ _ _ _ _ _ q322 q324 (@Cash.Proof.ajs (Scale.R g) q10 q91 q326)
                let q328 := Cash.Proof.node q31 q318
                let q329 := Cash.Proof.leaf ⟨0, 2, 0⟩ q95
                let q330 := Cash.Proof.node q326 q91
                have q331 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q328 q329) q330
                have q332 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q313 q319 q321) q327 q331
                have q333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                have q334 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q95)
                have q335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q334 rfl
                have q336 := @Cash.Proof.mulR (Scale.R g) _ q31 q98 q91 q91 q326 q330 q333 q335 (@Cash.Proof.ajs (Scale.R g) q10 q91 q326)
                have q337 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
                have q338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q337 rfl
                let q339 := Cash.Proof.pre q6 2 Cash.Proof.eps
                let q340 := Cash.Proof.leaf ⟨1, 0, 0⟩ q339
                have q341 := Cash.Proof.mulR _ _ _ _ _ _ q336 q338 (@Cash.Proof.ajs (Scale.R g) q10 q330 q340)
                let q342 := Cash.Proof.node q329 q340
                have q343 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q329 q340) (@Cash.Proof.aj (Scale.R g) q10 q328 q342)
                have q344 := @Cash.Proof.aLeaf (Scale.R g) q10 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                have q345 := @Cash.Proof.aLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                let q346 := Cash.Proof.leaf ⟨2, 0, 0⟩ q325
                let q347 := Cash.Proof.leaf ⟨0, 2, 0⟩ q11
                have q348 := Cash.Proof.both _ _ _ _ _ _ _ q344 q345 (@Cash.Proof.aj (Scale.R g) q10 q346 q347)
                have q349 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q328 q342) (Cash.Proof.node q346 q347)
                have q350 := Cash.Proof.mulL _ _ _ _ _ _ q332 q341 (Cash.Proof.both _ _ _ _ _ _ _ q343 q348 q349)
                have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q317) rfl
                let q352 := Cash.Proof.leaf ⟨0, 1, 0⟩ q317
                have q353 := Cash.Proof.mulL _ _ _ _ _ _ q221 q351 (@Cash.Proof.aj (Scale.R g) q10 q107 q352)
                have q354 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                have q355 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q339) (@Eq.refl Bool true)
                let q356 := Cash.Proof.leaf ⟨2, 0, 0⟩ q95
                let q357 := Cash.Proof.leaf ⟨0, 1, 0⟩ q339
                have q358 := Cash.Proof.mulL _ _ _ _ _ _ q354 q355 (@Cash.Proof.aj (Scale.R g) q10 q356 q357)
                let q359 := Cash.Proof.node q107 q352
                let q360 := Cash.Proof.node q356 q357
                have q361 := Cash.Proof.mulL _ _ _ _ _ _ q353 q358 (@Cash.Proof.aj (Scale.R g) q10 q359 q360)
                have q362 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q325) (@Eq.refl Bool true)
                have q363 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                let q364 := Cash.Proof.leaf ⟨0, 2, 0⟩ q325
                let q365 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                have q366 := Cash.Proof.mulL _ _ _ _ _ _ q362 q363 (@Cash.Proof.aj (Scale.R g) q10 q364 q365)
                have q367 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q359 q360) (Cash.Proof.node q364 q365)
                have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q371 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                have q372 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q329
                have q373 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q329) q347
                have q374 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q370 q371 q372) q369 q373
                have q375 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                have q376 := @Cash.Proof.left1 (Scale.R g) _ q364 q365 q347 Cash.Proof.z q364 q375 (@Cash.Proof.azr (Scale.R g) q10 q364)
                have q377 := @Cash.Proof.cLeaf (Scale.R g) q10 q95 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                have q378 := @Cash.Proof.left0 (Scale.R g) _ q356 q357 q329 Cash.Proof.z q357 q377 (@Cash.Proof.azl (Scale.R g) q10 q357)
                have q379 := @Cash.Proof.aLeaf (Scale.R g) q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                have q380 := Cash.Proof.left0 _ _ _ _ _ q379 (@Cash.Proof.aj (Scale.R g) q10 q31 q352)
                let q381 := Cash.Proof.node q31 q352
                have q382 := Cash.Proof.both _ _ _ _ _ _ _ q380 q378 (@Cash.Proof.aj (Scale.R g) q10 q381 q357)
                have q383 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q381 q357) q364
                have q385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q334 rfl
                have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q95) rfl
                have q387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                have q388 := Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@Cash.Proof.ajs (Scale.R g) q10 q98 q318)
                have q389 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q318 q98) q326
                have q390 := Cash.Proof.hmul _ _ _ _ _ q112 q177 (Cash.Proof.mulL _ _ _ _ _ _ q388 q385 q389)
                have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q325) rfl
                have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q317) rfl
                have q393 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q317) q329
                have q394 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q317) q329) q346
                have q395 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q392 q371 q393) q391 q394
                have q396 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q390 (@Cash.Proof.hpos (Scale.R g) q10 (⟨2, 0, 0⟩) rfl) q395
                have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                have q399 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj (Scale.R g) q10 q117 q84)
                have q400 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
                have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q400 rfl
                have q402 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
                have q403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q402 rfl
                let q404 := Cash.Proof.pre q3 2 Cash.Proof.eps
                let q405 := Cash.Proof.leaf ⟨0, 1, 0⟩ q404
                let q406 := Cash.Proof.pre q3 1 q11
                let q407 := Cash.Proof.leaf ⟨0, 1, 0⟩ q406
                have q408 := Cash.Proof.mulL _ _ _ _ _ _ q401 q403 (@Cash.Proof.aj (Scale.R g) q10 q405 q407)
                let q409 := Cash.Proof.node q405 q407
                have q410 := Cash.Proof.mulR _ _ _ _ _ _ q399 q408 (@Cash.Proof.ajs (Scale.R g) q10 q119 q409)
                have q411 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q28) rfl
                have q413 := Cash.Proof.mulR _ _ _ _ _ _ q411 q412 (@Cash.Proof.aj (Scale.R g) q10 q107 q117)
                have q414 := @Cash.Proof.aLeaf (Scale.R g) q10 q28 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                have q415 := Cash.Proof.right0 _ _ _ _ _ q414 (@Cash.Proof.aj _ _ _ q84)
                let q416 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q28) q84
                have q417 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q107 q409) q416
                have q418 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q107 q409) q415 q417
                have q421 := @Cash.Proof.aLeaf (Scale.R g) q10 q317 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                have q422 := Cash.Proof.both _ _ _ _ _ _ _ q85 q421 (@Cash.Proof.azl (Scale.R g) q10 q318)
                let q423 := Cash.Proof.node q405 q357
                have q424 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q357 q405) (@Cash.Proof.aj (Scale.R g) q10 q423 q407)
                let q425 := Cash.Proof.node q423 q407
                have q426 := Cash.Proof.right1 _ _ _ _ _ q424 (@Cash.Proof.aj (Scale.R g) q10 q329 q425)
                let q427 := Cash.Proof.node q329 q425
                have q428 := Cash.Proof.both _ _ _ _ _ _ _ q422 q426 (@Cash.Proof.aj (Scale.R g) q10 q318 q427)
                have q429 := @Cash.Proof.cLeaf (Scale.R g) q10 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                have q430 := @Cash.Proof.right0 (Scale.R g) _ q346 q416 q364 Cash.Proof.z q416 q429 (@Cash.Proof.azl (Scale.R g) q10 q416)
                let q431 := Cash.Proof.node q318 q427
                have q432 := Cash.Proof.both _ _ _ _ _ _ _ q428 q430 (@Cash.Proof.aj (Scale.R g) q10 q431 q416)
                have q434 := @Cash.Proof.aLeaf (Scale.R g) q10 q28 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                let q435 := Cash.Proof.node q84 q81
                have q436 := Cash.Proof.both _ _ _ _ _ _ _ q434 (@Cash.Proof.ajs (Scale.R g) q10 q81 q84) (@Cash.Proof.aj (Scale.R g) q10 q117 q435)
                let q437 := Cash.Proof.node q117 q435
                have q438 := Cash.Proof.left1 _ _ _ _ _ q436 (@Cash.Proof.aj (Scale.R g) q10 q304 q437)
                let q439 := Cash.Proof.node q304 q437
                have q440 := Cash.Proof.right1 _ _ _ _ _ q438 (@Cash.Proof.aj (Scale.R g) q10 q431 q439)
                have q442 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                have q443 := Cash.Proof.mulL _ _ _ _ _ _ q411 q442 (@Cash.Proof.aj (Scale.R g) q10 q107 q108)
                have q444 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q95)
                have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q444 rfl
                let q446 := Cash.Proof.leaf ⟨0, 1, 0⟩ q299
                have q447 := Cash.Proof.mulL _ _ _ _ _ _ q412 q445 (@Cash.Proof.ajs (Scale.R g) q10 q117 q446)
                have q448 := @Cash.Proof.aj (Scale.R g) q10 q109 (Cash.Proof.node q446 q117)
                have q449 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q443 q447 q448) (@Cash.Proof.mulR _ _ q31 q32 q84 q84 q407 _ q398 q403 (@Cash.Proof.ajs _ _ q84 q407)) (@Cash.Proof.both _ _ q109 _ q407 q84 _ _ _
                  (@Cash.Proof.left1 _ _ q107 q108 q407 _ _ (@Cash.Proof.aj _ _ q108 q407) (@Cash.Proof.aj _ _ q107 _)) (@Cash.Proof.left1 _ _ q446 q117 q84 q119 _ (@Cash.Proof.aj (Scale.R g) q10 q117 q84) (@Cash.Proof.aj _ _ q446 q119))
                  (@Cash.Proof.aj _ _ _ _))
                have q450 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q451 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q28) rfl
                have q452 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 q11) rfl
                have q453 := Cash.Proof.mulR _ _ _ _ _ _ q451 q452 (@Cash.Proof.aj (Scale.R g) q10 q32 q91)
                have q454 := Cash.Proof.mulR _ _ _ _ _ _ q450 q453 (@Cash.Proof.aj (Scale.R g) q10 q31 q92)
                have q455 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q456 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                have q457 := Cash.Proof.mulL _ _ _ _ _ _ q455 q456 (@Cash.Proof.aj (Scale.R g) q10 q32 q91)
                have q458 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q400 rfl
                have q459 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q11)
                have q460 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q459 rfl
                let q461 := Cash.Proof.leaf ⟨1, 0, 0⟩ q404
                let q462 := Cash.Proof.leaf ⟨1, 0, 0⟩ q406
                have q463 := Cash.Proof.mulR _ _ _ _ _ _ q458 q460 (@Cash.Proof.aj (Scale.R g) q10 q461 q462)
                have q464 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q402 rfl
                have q465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
                have q466 := @Cash.Proof.mulR (Scale.R g) _ q117 q84 q84 q462 q340 (Cash.Proof.node q340 q462) q464 q465 (@Cash.Proof.ajs (Scale.R g) q10 q462 q340)
                have q467 := @Cash.Proof.aLeaf (Scale.R g) q10 q406 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                let q468 := Cash.Proof.node q461 q340
                let q469 := Cash.Proof.leaf ⟨2, 0, 0⟩ q406
                have q470 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q461 q340) q467 (@Cash.Proof.aj (Scale.R g) q10 q468 q469)
                let q471 := Cash.Proof.node q468 q469
                have q472 := Cash.Proof.mulR _ _ _ _ _ _ q457 (Cash.Proof.mulL _ _ _ _ _ _ q463 q466 q470) (@Cash.Proof.ajs (Scale.R g) q10 q92 q471)
                have q473 := @Cash.Proof.aLeaf (Scale.R g) q10 q28 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                have q474 := Cash.Proof.both _ _ _ _ _ _ _ q473 q345 (@Cash.Proof.aj _ _ _ q347)
                have q475 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q31 q471) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q28) q347)
                have q476 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q31 q471) q474 q475
                have q478 := @Cash.Proof.cLeaf (Scale.R g) q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q479 := @Cash.Proof.aLeaf (Scale.R g) q10 q406 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                let q480 := Cash.Proof.node q468 q462
                have q481 := @Cash.Proof.right1 (Scale.R g) _ q468 q469 q407 q462 q480 q479 (@Cash.Proof.aj (Scale.R g) q10 q468 q462)
                have q482 := Cash.Proof.left1 _ _ _ _ _ q481 (@Cash.Proof.aj (Scale.R g) q10 q108 q480)
                let q483 := Cash.Proof.node q108 q480
                have q484 := Cash.Proof.both _ _ _ _ _ _ _ q478 q482 (@Cash.Proof.azl (Scale.R g) q10 q483)
                have q485 := @Cash.Proof.aLeaf (Scale.R g) q10 q28 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                have q486 := @Cash.Proof.aLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                have q487 := Cash.Proof.both _ _ _ _ _ _ _ q485 q486 (@Cash.Proof.aj (Scale.R g) q10 q32 q91)
                have q488 := Cash.Proof.left1 _ _ _ _ _ q487 (@Cash.Proof.aj (Scale.R g) q10 q446 q92)
                have q489 := @Cash.Proof.aj (Scale.R g) q10 q483 (Cash.Proof.node q446 q92)
                have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q315 rfl
                have q492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q297 rfl
                let q493 := Cash.Proof.leaf ⟨1, 0, 0⟩ q301
                have q494 := Cash.Proof.mulL _ _ _ _ _ _ q491 q492 (@Cash.Proof.aj (Scale.R g) q10 q352 q493)
                let q495 := Cash.Proof.node q493 q446
                have q496 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q493 q446) (@Cash.Proof.aj (Scale.R g) q10 q495 q92)
                let q497 := Cash.Proof.node q352 q483
                let q498 := Cash.Proof.node q495 q92
                have q499 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q352 q483) q496 (@Cash.Proof.aj (Scale.R g) q10 q497 q498)
                have q501 := @Cash.Proof.cLeaf (Scale.R g) q10 q317 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q502 := @Cash.Proof.aLeaf (Scale.R g) q10 q95 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q503 := @Cash.Proof.cLeaf (Scale.R g) q10 q404 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q504 := @Cash.Proof.cLeaf (Scale.R g) q10 q339 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q505 := @Cash.Proof.both (Scale.R g) _ q405 q357 q461 q340 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q504 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q506 := @Cash.Proof.cLeaf (Scale.R g) q10 q406 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q507 := @Cash.Proof.both (Scale.R g) _ q423 q407 q468 q462 Cash.Proof.z Cash.Proof.z Cash.Proof.z q505 q506 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q508 := @Cash.Proof.both (Scale.R g) _ q329 q425 q108 q480 q98 Cash.Proof.z q98 q502 q507 (@Cash.Proof.azr (Scale.R g) q10 q98)
                have q509 := Cash.Proof.both _ _ _ _ _ _ _ q501 q508 (@Cash.Proof.azl (Scale.R g) q10 q98)
                have q510 := @Cash.Proof.cLeaf (Scale.R g) q10 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q511 := @Cash.Proof.cLeaf (Scale.R g) q10 q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q512 := @Cash.Proof.both (Scale.R g) _ q302 q300 q493 q446 Cash.Proof.z Cash.Proof.z Cash.Proof.z q510 q511 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q513 := Cash.Proof.left0 _ _ _ _ _ q158 (@Cash.Proof.azl (Scale.R g) q10 q81)
                have q514 := Cash.Proof.both _ _ _ _ _ _ _ q29 q513 (@Cash.Proof.azl (Scale.R g) q10 q81)
                have q515 := @Cash.Proof.both (Scale.R g) _ q304 q437 q495 q92 Cash.Proof.z q81 q81 q512 q514 (@Cash.Proof.azl (Scale.R g) q10 q81)
                have q516 := @Cash.Proof.both (Scale.R g) _ q431 q439 q497 q498 q98 q81 (Cash.Proof.node q98 q81) q509 q515 (@Cash.Proof.aj (Scale.R g) q10 q98 q81)
                have q522 := @Cash.Proof.aLeaf (Scale.R g) q10 q95 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q523 := Cash.Proof.node q108 q357
                have q524 := @Cash.Proof.left0 (Scale.R g) _ q356 q357 q98 q108 q523 q522 (@Cash.Proof.aj (Scale.R g) q10 q108 q357)
                have q525 := Cash.Proof.both _ _ _ _ _ _ _ q380 q524 (@Cash.Proof.aj (Scale.R g) q10 q381 q523)
                have q526 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q381 q523) q364
                have q528 := @Cash.Proof.aLeaf (Scale.R g) q10 q95 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                have q529 := Cash.Proof.both _ _ _ _ _ _ _ q528 q424 (@Cash.Proof.aj (Scale.R g) q10 q98 q425)
                let q530 := Cash.Proof.node q98 q425
                have q531 := Cash.Proof.both _ _ _ _ _ _ _ q422 q529 (@Cash.Proof.aj (Scale.R g) q10 q318 q530)
                have q532 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q318 q530) q416
                have q541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q317) rfl
                let q543 := Cash.Proof.leaf ⟨0, 1, 1⟩ q317
                have q544 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q543
                have q545 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q339) rfl
                let q547 := Cash.Proof.leaf ⟨0, 1, 1⟩ q339
                have q548 := Cash.Proof.mulL _ _ _ _ _ _ q545 q546 (@Cash.Proof.aj (Scale.R g) q10 q108 q547)
                let q549 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q543
                let q550 := Cash.Proof.node q108 q547
                have q551 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q541 q542 q544) q548 (@Cash.Proof.aj (Scale.R g) q10 q549 q550)
                have q552 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q325) rfl
                have q553 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                let q554 := Cash.Proof.leaf ⟨0, 1, 0⟩ q325
                have q555 := Cash.Proof.mulL _ _ _ _ _ _ q552 q553 (@Cash.Proof.aj (Scale.R g) q10 q554 q84)
                have q556 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q549 q550) (Cash.Proof.node q554 q84)
                have q558 := @Cash.Proof.left1 (Scale.R g) _ q554 q84 q91 Cash.Proof.z q554 q158 (@Cash.Proof.azr (Scale.R g) q10 q554)
                have q559 := @Cash.Proof.left0 (Scale.R g) _ q108 q547 q98 Cash.Proof.z q547 q96 (@Cash.Proof.azl (Scale.R g) q10 q547)
                have q560 := @Cash.Proof.aLeaf (Scale.R g) q10 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                let q561 : (Scale.R g) := Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps
                have q562 := Cash.Proof.left0 _ _ _ _ _ q560 (@Cash.Proof.aj (Scale.R g) q10 q561 q543)
                let q563 := Cash.Proof.node q561 q543
                have q564 := Cash.Proof.both _ _ _ _ _ _ _ q562 q559 (@Cash.Proof.aj (Scale.R g) q10 q563 q547)
                have q565 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q563 q547) q554
                have q567 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q315 rfl
                have q568 := Cash.Proof.mulR _ _ _ _ _ _ q442 q567 (@Cash.Proof.ajs (Scale.R g) q10 q108 q352)
                have q569 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q317) rfl
                have q570 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q95) rfl
                let q571 := Cash.Proof.leaf ⟨1, 0, 1⟩ q95
                have q572 := Cash.Proof.mulL _ _ _ _ _ _ q569 q570 (@Cash.Proof.aj (Scale.R g) q10 q543 q571)
                have q573 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q177 q306 q568) (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 1⟩) rfl) q572
                have q574 := @Cash.Proof.aLeaf (Scale.R g) q10 q317 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                have q575 := Cash.Proof.left1 _ _ _ _ _ q574 (@Cash.Proof.aj (Scale.R g) q10 q561 q352)
                let q576 := Cash.Proof.node q561 q352
                let q577 := Cash.Proof.node q571 q547
                have q578 := Cash.Proof.both _ _ _ _ _ _ _ q575 (@Cash.Proof.ajs (Scale.R g) q10 q547 q571) (@Cash.Proof.aj (Scale.R g) q10 q576 q577)
                have q579 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q576 q577) q554
                have q581 := @Cash.Proof.cLeaf (Scale.R g) q10 q339 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                let q582 := Cash.Proof.leaf ⟨1, 0, 1⟩ q339
                have q583 := @Cash.Proof.right1 (Scale.R g) _ q571 q547 q582 Cash.Proof.z q571 q581 (@Cash.Proof.azr (Scale.R g) q10 q571)
                have q584 := Cash.Proof.right1 _ _ _ _ _ q583 (@Cash.Proof.aj (Scale.R g) q10 q576 q571)
                have q585 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q576 q571) q554
                have q586 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q339) rfl
                have q593 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q15) rfl
                have q594 := Cash.Proof.mulL _ _ _ _ _ _ q570 q593 (@Cash.Proof.aj _ _ q571 _)
                have q595 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q15) rfl
                have q597 := Cash.Proof.mulL _ _ _ _ _ _ q595 q596 (@Cash.Proof.aj _ _ _ _)
                have q598 := @Cash.Proof.cLeaf (Scale.R g) q10 q15 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                let q599 := Cash.Proof.leaf ⟨0, 1, 1⟩ q28
                have q600 := Cash.Proof.left1 _ _ _ _ _ q598 (@Cash.Proof.azr (Scale.R g) q10 q599)
                have q601 := Cash.Proof.right1 _ _ _ _ _ q600 (@Cash.Proof.aj (Scale.R g) q10 q571 q599)
                have q603 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                have q604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                have q605 := Cash.Proof.mulL _ _ _ _ _ _ q603 q604 (@Cash.Proof.aj _ _ _ _)
                have q607 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q571
                have q608 := @Cash.Proof.cLeaf (Scale.R g) q10 q28 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                have q609 := Cash.Proof.both _ _ _ _ _ _ _ q607 q608 (@Cash.Proof.azr _ _ _)
                have q611 := @Cash.Proof.cLeaf (Scale.R g) q10 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                have q612 := Cash.Proof.left0 _ _ _ _ _ q611 (@Cash.Proof.azl (Scale.R g) q10 q352)
                have q613 := @Cash.Proof.aLeaf (Scale.R g) q10 q95 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                have q614 := Cash.Proof.both _ _ _ _ _ _ _ q612 q613 (@Cash.Proof.aj (Scale.R g) q10 q352 q108)
                have q615 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q352 q108) q554
                have q626 := @Cash.Proof.right1 (Scale.R g) _ q54 q26 q67 Cash.Proof.z q54 q285 (@Cash.Proof.azr (Scale.R g) q10 q54)
                let q627 := Cash.Proof.node q54 q58
                have q628 := @Cash.Proof.right0 (Scale.R g) _ q57 q58 q67 q54 q627 q626 (@Cash.Proof.aj (Scale.R g) q10 q54 q58)
                have q629 := Cash.Proof.both _ _ _ _ _ _ _ q284 q628 (@Cash.Proof.azl (Scale.R g) q10 q627)
                have q630 := Cash.Proof.right1 _ _ _ _ _ q280 (@Cash.Proof.azr (Scale.R g) q10 q54)
                have q647 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q238) rfl
                have q648 := Cash.Proof.mulL _ _ _ _ _ _ q212 q647 (@Cash.Proof.aj _ _ _ _)
                have q650 := @Cash.Proof.ajs (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q238) q24
                have q651 := @Cash.Proof.right0 (Scale.R g) _ q56 q55 q69 Cash.Proof.z q55 q52 (@Cash.Proof.azl (Scale.R g) q10 q55)
                let q652 := Cash.Proof.node q57 q55
                have q653 := @Cash.Proof.right1 (Scale.R g) _ q57 q58 q69 q55 q652 q651 (@Cash.Proof.aj (Scale.R g) q10 q57 q55)
                have q654 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q238)) q652
                have q655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q238) rfl
                have q656 := Cash.Proof.mulL _ _ _ _ _ _ q655 q275 (@Cash.Proof.aj _ _ _ q69)
                have q673 := fun (q262 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q24 q60)) => have q635 := (fun (q263 : Cash.Proof.Holds Cash.Proof.Kind.eq q82) => have q267 := (Cash.Proof.hadd _ _ _ _ _
                  (@Cash.Proof.heqMul _ _ q82 q107 _ q263 q103) q112 (@Cash.Proof.right1 _ _ q109 q84 _ _ _ (@Cash.Proof.left1 _ _ q117 q133 q84 _ _ (@Cash.Proof.ajs _ _ q133 q84) (@Cash.Proof.aj _ _ q117 _))
                  (@Cash.Proof.aj _ _ q109 _)) :); have q268 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q100 q267 q120 :); have q278 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q82 q107 _ q263 q103) q134 :);
                  have q283 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q278 q277) q262 q282 :); have q289 := (fun (q266 : Cash.Proof.Holds Cash.Proof.Kind.ge q93) => have q269 := (Cash.Proof.heqMul _ _ _
                  (Cash.Proof.heq _ _ q266 q268 q89) q125 :); have q288 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q269 q274) q283 q287 :); (Cash.Proof.hfalse q288 :) :); have q620 := (fun
                  (q264 : Cash.Proof.Holds Cash.Proof.Kind.gt q84) => have q309 := (fun (q307 : Cash.Proof.Holds Cash.Proof.Kind.eq q91) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q307 q264 q87) :); have q310 := (Or.resolve_right
                  (Or.imp q156 q162 (And.right q163)) q309 :); have q368 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q310 q350) (Cash.Proof.mulL _ _ _ _ _ _ q361 q366 q367) :); have q384 := (Cash.Proof.hadd _ _ _ _ _ q368
                  (Cash.Proof.heqMul _ _ _ q310 q374) (Cash.Proof.both _ _ _ _ _ _ _ q382 q376 q383) :); have q521 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q310 q374) q177 (@Cash.Proof.left0 _ _ _ q347 q108 _ _
                  (@Cash.Proof.left1 _ _ _ q329 q108 q98 _ q502 (@Cash.Proof.aj _ _ _ q98)) (@Cash.Proof.aj _ _ _ q347)) :); have q527 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q368 q521
                  (Cash.Proof.both _ _ _ _ _ _ _ q525 q376 q526) :); have q539 := (fun (q265 : Cash.Proof.Holds Cash.Proof.Kind.gt q205) => have q537 := (fun (q290 : Cash.Proof.Holds Cash.Proof.Kind.gt q142) =>
                  have q419 := (Cash.Proof.hmul _ _ _ _ _ q290 q265 (Cash.Proof.mulL _ _ _ _ _ _ q413 q410 q418) :); have q420 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q396 q419
                  (@Cash.Proof.both _ _ _ q346 _ q416 _ _ _ (@Cash.Proof.both _ _ _ q329 q107 q409 _ _ _ (@Cash.Proof.ajs _ _ _ q107) (@Cash.Proof.aj _ _ q329 q409) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q346 q416)
                  (@Cash.Proof.aj _ _ _ _)) :); have q433 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q384 q420 q432 :); have q441 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                  (Cash.Proof.hmul _ _ _ _ _ q219 q306 q305) q433 q440 :); have q477 := (Cash.Proof.hmul _ _ _ _ _ q290 q290 (Cash.Proof.mulL _ _ _ _ _ _ q454 q472 q476) :);
                  have q490 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q112 q190 q449) q477 (Cash.Proof.both _ _ _ _ _ _ _ q484 q488 q489) :);
                  have q500 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q100 q177 q494) q490 q499 :);
                  have q517 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q441 q500 q516 :); have q519 := (fun (q291 : Cash.Proof.Holds Cash.Proof.Kind.eq q153) =>
                  have q518 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q291 q517 q171 :); (Cash.Proof.hfalse q518 :) :); have q520 := (Or.resolve_left (Or.imp q145 q150 (And.right q151)) q519 :);
                  have q533 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q527 q420 (Cash.Proof.both _ _ _ _ _ _ _ q531 q430 q532) :); have q534 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                  (Cash.Proof.hmul _ _ _ _ _ q219 q306 q305) q533 (@Cash.Proof.right1 _ _ _ q416 _ q439 _ q438 (@Cash.Proof.aj _ _ _ q439)) :); have q535 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q534 q500
                  (@Cash.Proof.both _ _ _ q439 q497 q498 _ q81 q81 (@Cash.Proof.both _ _ q318 q530 q352 q483 _ _ _ q501 (@Cash.Proof.both _ _ q98 q425 q108 q480 _ _ _ q104 q507 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z))
                  (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) q515 (@Cash.Proof.azl (Scale.R g) q10 q81)) :); have q536 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q520 q535 q170 :); (Cash.Proof.hfalse q536 :) :); (Or.elim
                  (Cash.Proof.branchWeak _ _ q89) q289 q537 :) :); have q557 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q310 q350) (Cash.Proof.mulL _ _ _ _ _ _ q551 q555 q556) :); have q566 := (Cash.Proof.hadd _ _ _ _ _ q557 q310
                  (Cash.Proof.both _ _ _ _ _ _ _ q564 q558 q565) :); have q580 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q566 q573 (Cash.Proof.left0 _ _ _ _ _ q578 q579) :); have q587 := (@Cash.Proof.hmul
                  (Scale.R g) _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q340 q561 q582 (Cash.Proof.hmul _ _ _ _ _ q264 q264 q465) (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 1⟩) rfl) q586 :);
                  have q588 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q587 q580 (Cash.Proof.right0 _ _ _ _ _ q584 q585) :); have q618 := (fun (q540 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q107 q117)) =>
                  have q591 := (fun (q589 : Cash.Proof.Holds Cash.Proof.Kind.eq q133) => have q590 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q589 (@Cash.Proof.hadd _ _ _ _ _ _ q81 q540 (@Cash.Proof.hadd _ _ _ _ q82 q31 _ q263
                  (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.ajs _ _ q82 q31)) (@Cash.Proof.both _ _ q107 q117 q31 q82 _ q81 q81 q478 (@Cash.Proof.right0 _ _ q32 q81 q117 _ q81 q29 (@Cash.Proof.azl (Scale.R g) q10 q81))
                  (@Cash.Proof.azl (Scale.R g) q10 q81))) q170 :); (Cash.Proof.hfalse q590 :) :); have q592 := (Or.resolve_right (Or.imp q145 q150 (And.right q151)) q591 :); have q602 := (Cash.Proof.hadd _ _ _ _ _
                  (Cash.Proof.heqMul _ _ _ q263 q597) (Cash.Proof.heqMul _ _ _ q592 q594) q601 :); have q606 := (Cash.Proof.hmul _ _ _ _ _ q540 (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 1⟩) rfl) q605 :);
                  have q610 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q606 q602 q609 :); have q616 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q588 q610 (Cash.Proof.left0 _ _ _ _ _ q614 q615) :);
                  have q617 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q390 q616 (@Cash.Proof.both _ _ _ q326 _ q554 _ _ _ (@Cash.Proof.both _ _ q318 q98 q352 q108 _ _ _ q501 q104 (@Cash.Proof.azl
                  (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q325 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q617 :) :); (Or.elim
                  (@Cash.Proof.branchStrong _ _ q205 _ q192) q539 q618 :) :); have q633 := (fun (q621 : Cash.Proof.Holds Cash.Proof.Kind.ge q91) => have q622 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q187 q621 q158) q13 :);
                  have q623 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q621 q268 (@Cash.Proof.right1 _ _ q107 q119 q91 q117 _ (@Cash.Proof.right1 _ _ q117 q84 q91 _ q117 q87 (@Cash.Proof.azr _ _ q117)) (@Cash.Proof.aj
                  (Scale.R g) q10 q107 q117)) :); have q624 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q190 q623 q192) q27 :); have q625 := (Cash.Proof.heqMul _ _ _ q624 (@Cash.Proof.mulL _ _ q24 q26 q107 q65 q67 _ q270 q272
                  (@Cash.Proof.aj _ _ q65 q67)) :); have q631 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q278 q277) (Cash.Proof.hadd _ _ _ _ _ q625 q262 q629) q630 :);
                  have q632 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q622 q631 q50 :); (Cash.Proof.hfalse q632 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q158) q620 q633 :) :); have q671 := (fun
                  (q636 : Cash.Proof.Holds Cash.Proof.Kind.eq q205) => have q639 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.heqMul _ _ _ q107 _ (@Cash.Proof.heqMul _ _ q205 q24 _ q636 q27)
                  (@Cash.Proof.mulL _ _ q24 q26 q107 q65 q67 _ q270 q272 (@Cash.Proof.aj _ _ q65 q67))) (@Cash.Proof.heqMul _ _ q205 _ _ q636 (Cash.Proof.mulL _ _ _ _ _ _ q208 q209 q210)) (@Cash.Proof.both _ _ q65 q67 _ q70 _ _ _
                  (@Cash.Proof.ajs _ _ q65 _) (@Cash.Proof.aj _ _ q67 q70) (@Cash.Proof.aj _ _ _ _)) :); have q642 := (fun (q640 : Cash.Proof.Holds Cash.Proof.Kind.eq q133) => have q641 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q640
                  (@Cash.Proof.hadd _ _ _ _ _ _ q81 q225 (@Cash.Proof.heqMul _ _ q205 q107 _ q636 q222) q224) q170 :); (Cash.Proof.hfalse q641 :) :); have q643 := (Or.resolve_right (Or.imp q145 q150 (And.right q151)) q642 :);
                  have q644 := (Cash.Proof.hadd _ _ _ _ _ q219 q643 (@Cash.Proof.right1 _ _ q108 q133 q82 q32 _ (@Cash.Proof.left1 _ _ q32 q81 q133 _ q32 q115 (@Cash.Proof.azr _ _ q32)) (@Cash.Proof.aj _ _ q108 q32)) :);
                  have q645 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q644 (@Cash.Proof.heqMul _ _ q205 q107 _ q636 q222) q231 :); have q646 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q306 q645 q105) q236 :);
                  have q649 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q639 (Cash.Proof.heqMul _ _ _ q646 q648) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ q65 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true))
                  (@Cash.Proof.aj _ _ q65 _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q657 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q643 q245) q656 :); have q658 := (Cash.Proof.hadd _ _ _ _ _ q657 q262
                  (Cash.Proof.both _ _ _ _ _ _ _ q650 q653 q654) :); have q659 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q649 q658 (@Cash.Proof.both _ _ _ _ _ q652 _ q54 q54 (@Cash.Proof.both _ _ q65 _ q24 _ _ _ _ q284
                  (@Cash.Proof.cLeaf _ _ q238 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.both _ _ q67 q70 q57 q55 q54 _ q54 q626 q279 (@Cash.Proof.azr (Scale.R g) q10 q54))
                  (@Cash.Proof.azl _ _ q54)) :); have q661 := (fun (q637 : Cash.Proof.Holds Cash.Proof.Kind.ge q91) => have q638 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q187 q637 q158) q13 :);
                  have q660 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q638 q659 q50 :); (Cash.Proof.hfalse q660 :) :); have q669 := (fun (q662 : Cash.Proof.Holds Cash.Proof.Kind.gt q84) => have q665 := (fun
                  (q663 : Cash.Proof.Holds Cash.Proof.Kind.eq q91) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q663 q662 q87) :); have q666 := (Or.resolve_right (Or.imp q156 q162 (And.right q163)) q665 :);
                  have q667 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q644 (@Cash.Proof.hadd _ _ _ _ _ q84 q142 (@Cash.Proof.heqMul _ _ q205 q107 _ q636 q222) q662 (@Cash.Proof.left1 _ _ q107 q117 q84 q119 q142
                  (@Cash.Proof.aj (Scale.R g) q10 q117 q84) (@Cash.Proof.aj (Scale.R g) q10 q107 q119))) (@Cash.Proof.both _ _ q108 q32 q107 q119 q109 q84 _ (@Cash.Proof.ajs (Scale.R g) q10 q108 q107)
                  (@Cash.Proof.right0 _ _ q117 q84 q32 _ q84 q86 (@Cash.Proof.azl _ _ q84)) (@Cash.Proof.aj _ _ q109 q84)) :); have q668 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q666 q667
                  (@Cash.Proof.both _ _ _ q91 q109 q84 _ _ _ q105 q87 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q668 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q87) q661 q669 :) :);
                  (Or.elim (Or.imp q75 q78 (And.right q79)) q635 q671 :)
                have q675 := fun (q1 : ¬q4 = q7) => Or.elim (Or.imp q47 q63 (Cash.Proof.neCases _ _ _ q1)) q261 q673
                exact Classical.byContradiction q675)
@[simp] theorem seg_self (t : g.R) : X.seg X t = X := by (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max t 0) 1) * x + min (max t 0) 1 * x = x from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                             exact Iff.mpr (@Joint.rep_eq g A V X X _ _ X _ _ (@Joint.rep_seg g A V X X _ X X _ _ t (@Joint.rep_X g _ _ _ _ _ _ _ X X _) (@Joint.rep_X g _ _ _ _ _ _ _ X X _))
                                                               (@Joint.rep_X g _ _ _ _ _ _ _ X X _)) (@Joint.last _ A V X X (joint X X) _ q3)); intro _ _); 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 _
                                                                  let q2 := (1 - min (max t 0) 1) * qi1 + min (max t 0) 1 * qi1
                                                                  have q4 := @Scale.instIsStrictOrderedRingR g
                                                                  let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                  have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                  have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                  have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (min (max t 0) 1) _ _ _ 1 q6) rfl
                                                                  have q9 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min (max t 0) 1) 1
                                                                    (Cash.Proof.pre qi1 1 Cash.Proof.eps)))
                                                                  have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _)
                                                                    (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (Cash.Proof.mulL _ _ _ _ _ _ q7 q8 q9)
                                                                  have q11 := @Cash.Proof.normAtom (Scale.R g) q5 (min (max t 0) 1)
                                                                  have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (min (max t 0) 1) _ _ _ 1 q6) rfl
                                                                  have q13 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q12
                                                                  have q14 := @Cash.Proof.azr (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                  have q15 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre (min (max t 0) 1) 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q16 := Cash.Proof.normAdd _ _ _ _ _ q10 q13 (Cash.Proof.left1 _ _ _ _ _ q15 q14)
                                                                  have q17 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (Cash.Proof.normNeg _ _ _ q16 q17) q17
                                                                  have q19 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 qi1) => Cash.Proof.certify _ _ _ _ q18 q3
                                                                  have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q17
                                                                  have q23 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q2) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q21 q17) q20
                                                                  have q25 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                  have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q25
                                                                  have q28 := fun (q24 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26 (@Cash.Proof.azl
                                                                    (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                                                  have q31 := fun (q1 : ¬q2 = qi1) => have q29 := (Or.resolve_left (Or.imp q19 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q29
                                                                    (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                                                                  exact Classical.byContradiction q31)
@[simp] theorem seg_zero : X.seg Y 0 = X := by (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max 0 0) 1) * x + min (max 0 0) 1 * y = x from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                   exact Iff.mpr (@Joint.rep_eq g A V X Y _ _ X _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ _ (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _))
                                                     (@Joint.rep_X g _ _ _ _ _ _ _ X Y _)) (@Joint.last _ A V X Y (joint X Y) _ q3)); intro _ _); 
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2
                                                          let q2 : (Scale.R g) := max 0 0
                                                          let q3 := min q2 1
                                                          let q4 := (1 - q3) * qi1 + q3 * qi2
                                                          have q6 := @Scale.instIsStrictOrderedRingR g
                                                          let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                          let q8 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q8) rfl
                                                          have q10 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
                                                          have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                                          let q12 := Cash.Proof.pre q3 1 q8
                                                          let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                          have q14 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13
                                                          have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ q3 _ _ (@Cash.Proof.normAtom _ _ q3)
                                                            (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q14)
                                                          have q16 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                          have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q16) rfl
                                                          have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q17
                                                          have q19 := Cash.Proof.normAdd _ _ _ _ _ q15 q18 (@Cash.Proof.left1 _ _ _ q13 _ _ _ (@Cash.Proof.aj _ _ q13 _) (@Cash.Proof.aj _ _ _ _))
                                                          have q20 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q21 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q22 := Cash.Proof.pre q3 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                          have q23 := @Cash.Proof.cLeaf (Scale.R g) q7 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q21 q23 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                          have q25 := Cash.Proof.both _ _ _ _ _ _ _ q20 q24 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                          have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (Cash.Proof.normNeg _ _ _ q19 q25) (@Cash.Proof.right0 _ _ _ _ _ _ _ q20 (@Cash.Proof.azl _ _ _))
                                                          have q27 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 qi1) => Cash.Proof.certify _ _ _ _ q26 q5
                                                          have q30 := fun (q28 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q4 qi1 _ _ _ q19 (@Cash.Proof.normNeg _ _ qi1 _ _
                                                            (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q20) (@Cash.Proof.left0 _ _ _ _ _ _ _ q20 (@Cash.Proof.azl _ _ _))) q28
                                                          let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                          let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                          let q35 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                          have q36 := @Cash.Proof.cLeaf (Scale.R g) q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q36
                                                          let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                                          have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) q37 (@Cash.Proof.azl (Scale.R g) q7 q38)
                                                          have q41 := fun (q34 : @Eq (Scale.R g) (max 0 0) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q34
                                                          have q42 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 0 0)
                                                          let q45 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                          have q46 := @Cash.Proof.cLeaf (Scale.R g) q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q46
                                                          let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                                          let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                                                          have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q47 (@Cash.Proof.ajs (Scale.R g) q7 q48 q49)
                                                          have q52 := fun (q44 : min q2 1 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q44
                                                          have q55 := fun (q53 : min q2 1 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q49 _ (@Cash.Proof.normOne _ _) q47
                                                            (@Cash.Proof.aj _ _ _ q49)) q53
                                                          have q56 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 q2 1)
                                                          let q58 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q49
                                                          have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps) rfl
                                                          have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q45) (@Eq.refl Bool true)
                                                          let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                          have q62 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q61
                                                          have q64 := And.left (@Cash.Rules.min_rule (Scale.R g) q7 q2 1)
                                                          have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 q64
                                                          have q66 := Cash.Proof.left1 _ _ _ _ _ q36 (@Cash.Proof.azr (Scale.R g) q7 q49)
                                                          have q67 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q49
                                                          have q69 := @Cash.Proof.cLeaf (Scale.R g) q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q46 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                          have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q35) rfl
                                                          have q76 := @Cash.Proof.cLeaf (Scale.R g) q7 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q77 := @Cash.Proof.left1 (Scale.R g) _ q61 q38 q48 Cash.Proof.z q61 q76 (@Cash.Proof.azr (Scale.R g) q7 q61)
                                                          have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                          have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q12) rfl
                                                          have q83 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q84 := @Cash.Proof.left0 (Scale.R g) _ q32 q33 q13 Cash.Proof.z q33 q83 (@Cash.Proof.azl (Scale.R g) q7 q33)
                                                          have q88 := fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q32 q33)) => have q87 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq q38) =>
                                                            have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hadd _ _ _ _ _ q65 q43 q66) q67 :); have q72 := (fun
                                                            (q57 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => have q63 := (Cash.Proof.heqMul _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q62) :);
                                                            have q71 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q63 q68 q70 :); (Cash.Proof.hfalse q71 :) :); have q73 := (Or.resolve_right (Or.imp q52 q55 (And.right q56)) q72 :);
                                                            have q74 := (Cash.Proof.heqMul _ _ _ q73 (@Cash.Proof.mulL _ _ q49 q48 _ q61 q38 _ q60 (@Cash.Proof.mLeaf _ _ q35 _ q35 _ _ _ (@Cash.Proof.epsR _ _ q35) (@Eq.refl Bool true))
                                                            (@Cash.Proof.aj _ _ q61 q38)) :); have q78 := (@Cash.Proof.hadd (Scale.R g) _ Cash.Proof.Kind.eq Cash.Proof.Kind.eq (Cash.Proof.node q61 q38) q48 q61 q74
                                                            (Cash.Proof.heqMul _ _ _ q43 q75) q77 :); have q80 := (@Cash.Proof.heqMul (Scale.R g) _ q61 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q32 q78 q79 :); have q82 := (@Cash.Proof.heqMul
                                                            (Scale.R g) _ q32 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q13 q80 q81 :); have q85 := (@Cash.Proof.hadd (Scale.R g) _ Cash.Proof.Kind.gt Cash.Proof.Kind.eq
                                                            (Cash.Proof.node q32 q33) q13 q33 q31 q82 q84 :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q78 q17) q85 q23 :);
                                                            (Cash.Proof.hfalse q86 :) :); (Or.elim (Or.imp q41 q41 (And.right q42)) q87 q87 :)
                                                          have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q22) rfl
                                                          have q99 := @Cash.Proof.cLeaf (Scale.R g) q7 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q103 := fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22))) => have q101 := (fun
                                                            (q90 : Cash.Proof.Holds Cash.Proof.Kind.eq q38) => have q93 := (fun (q91 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ _ q58 _
                                                            (@Cash.Proof.heqMul _ _ q58 _ _ q91 (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q62)) (@Cash.Proof.hadd _ _ _ _ _ q49 q58 (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 0⟩) rfl)
                                                            (@Cash.Proof.hadd _ _ _ _ _ q38 q49 q65 q90 q66) q67) q70) :); have q94 := (Or.resolve_right (Or.imp q52 q55 (And.right q56)) q93 :); have q95 := (Cash.Proof.heqMul _ _ _ q94
                                                            (@Cash.Proof.mulL _ _ q49 q48 _ q61 q38 _ q60 (@Cash.Proof.mLeaf _ _ q35 _ q35 _ _ _ (@Cash.Proof.epsR (Scale.R g) q7 q35) (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ q61 q38)) :);
                                                            have q96 := (Cash.Proof.hadd _ _ _ _ _ q95 (Cash.Proof.heqMul _ _ _ q90 q75) q77 :); have q98 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q96 q17) q97 :);
                                                            have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q98 (@Cash.Proof.hadd _ _ _ _ _ q32 _ q89 (@Cash.Proof.heqMul _ _ q61 _ q32 q96 q79)
                                                            (@Cash.Proof.left0 _ _ q13 _ q32 _ _ q21 (@Cash.Proof.azl _ _ _))) q99 :); (Cash.Proof.hfalse q100 :) :); (Or.elim (Or.imp q41 q41 (And.right q42)) q101 q101 :)
                                                          have q105 := fun (q1 : ¬q4 = qi1) => Or.elim (Or.imp q27 q30 (Cash.Proof.neCases _ _ _ q1)) q88 q103
                                                          exact Classical.byContradiction q105)
@[simp] theorem seg_one : X.seg Y 1 = Y := by (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max 1 0) 1) * x + min (max 1 0) 1 * y = y from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
                                                  exact Iff.mpr (@Joint.rep_eq g A V X Y _ _ Y _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ _ (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _))
                                                    (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _)) (@Joint.last _ A V X Y (joint X Y) _ q3)); intro _ _); 
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2
                                                         let q2 : (Scale.R g) := max 1 0
                                                         let q3 := min q2 1
                                                         let q4 := (1 - q3) * qi1 + q3 * qi2
                                                         have q6 := @Scale.instIsStrictOrderedRingR g
                                                         let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                         let q8 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                         have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q8) rfl
                                                         have q10 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
                                                         have q11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                                         let q12 := Cash.Proof.pre q3 1 q8
                                                         let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                         have q14 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13
                                                         have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ q3 _ _ (@Cash.Proof.normAtom _ _ q3)
                                                           (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q14)
                                                         let q16 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                         have q17 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q16)
                                                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                         have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q18
                                                         have q20 := Cash.Proof.normAdd _ _ _ _ _ q15 q19 (@Cash.Proof.left1 _ _ _ q13 _ _ _ (@Cash.Proof.aj _ _ q13 _) (@Cash.Proof.aj _ _ _ _))
                                                         have q21 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q22 := @Cash.Proof.cLeaf (Scale.R g) q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         let q23 := Cash.Proof.pre q3 1 q16
                                                         have q24 := @Cash.Proof.cLeaf (Scale.R g) q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q25 := Cash.Proof.both _ _ _ _ _ _ _ q22 q24 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                         have q26 := Cash.Proof.both _ _ _ _ _ _ _ q21 q25 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                         have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) (Cash.Proof.normNeg _ _ _ q20 q26) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                           (@Cash.Proof.aj _ _ _ _))
                                                         have q28 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 qi2) => Cash.Proof.certify _ _ _ _ q27 q5
                                                         have q30 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q30
                                                         have q32 := Cash.Proof.normSub _ _ _ _ _ q20 q31 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                         have q33 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt qi2 q4) => Cash.Proof.certify _ _ _ _ q32 q29
                                                         let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                         let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                         let q37 := Cash.Proof.node q35 q36
                                                         let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                         let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                         let q41 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                         have q42 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q42
                                                         let q44 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                         let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                         let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                                                         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q43 (@Cash.Proof.ajs (Scale.R g) q7 q45 q46)
                                                         have q49 := fun (q40 : min q2 1 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q40
                                                         have q52 := fun (q50 : min q2 1 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ q46 _ (@Cash.Proof.normOne _ _) q43 (@Cash.Proof.aj _ _ _ q46)) q50
                                                         have q53 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 q2 1)
                                                         let q55 := Cash.Proof.node q46 q45
                                                         have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q41) (@Eq.refl Bool true)
                                                         have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q44) rfl
                                                         let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                         have q59 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) q58
                                                         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                         have q62 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q44)
                                                         have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                                                         let q64 := Cash.Proof.pre qi1 1 q44
                                                         have q65 := @Cash.Proof.ajs (Scale.R g) q7 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
                                                         have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q64) (@Eq.refl Bool true)
                                                         have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q12) rfl
                                                         have q69 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q13
                                                         have q72 := @Cash.Proof.cLeaf (Scale.R g) q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q72
                                                         let q74 : (Scale.R g) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                         have q75 := @Cash.Proof.normSub (Scale.R g) _ 1 q2 q74 q58 (Cash.Proof.node q74 q58) (@Cash.Proof.normOne (Scale.R g) q7) q73 (@Cash.Proof.aj (Scale.R g) q7 q74 q58)
                                                         have q77 := fun (q71 : @Eq (Scale.R g) (max 1 0) 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 q71
                                                         have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) q73 (@Cash.Proof.azl (Scale.R g) q7 q58)
                                                         have q81 := fun (q78 : @Eq (Scale.R g) (max 1 0) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q78
                                                         have q82 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 1 0)
                                                         have q84 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 1 0)
                                                         have q85 := @Cash.Proof.cLeaf (Scale.R g) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q7) q85
                                                         have q87 := @Cash.Proof.ajs (Scale.R g) q7 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q86 q87
                                                         have q89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 q84
                                                         have q90 := Cash.Proof.right0 _ _ _ _ _ q85 (@Cash.Proof.azl (Scale.R g) q7 q45)
                                                         have q91 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Scale.R g) q7 (⟨1, 0, 0⟩) rfl) q89 q90
                                                         have q92 := @Cash.Proof.cLeaf (Scale.R g) q7 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q94 := fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq q58) => have q93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q91 q92 :); (Cash.Proof.hfalse q93 :)
                                                         have q95 := Or.resolve_right (Or.imp q77 q81 (And.right q82)) q94
                                                         have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q16) rfl
                                                         have q97 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q44)
                                                         have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
                                                         let q99 := Cash.Proof.pre qi2 1 q44
                                                         let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                                         have q101 := Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@Cash.Proof.aj (Scale.R g) q7 q35 q100)
                                                         have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q16) rfl
                                                         have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q99) (@Eq.refl Bool true)
                                                         let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                         let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                                         have q106 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.aj (Scale.R g) q7 q104 q105)
                                                         have q107 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q95 q101) q106
                                                         have q108 := Cash.Proof.hadd _ _ _ _ _ q107 (@Cash.Proof.heqMul _ _ _ _ _ q95 (@Cash.Proof.mulL _ _ q74 q58 _ _ _ _ q9 q63 (@Cash.Proof.aj _ _ _ _)))
                                                           (@Cash.Proof.both _ _ q104 q105 _ _ _ _ _ (@Cash.Proof.aj _ _ q104 _) (@Cash.Proof.ajs _ _ q105 _) (@Cash.Proof.aj _ _ _ _))
                                                         have q109 := @Cash.Proof.cLeaf (Scale.R g) q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                                         have q111 := @Cash.Proof.right1 (Scale.R g) _ q100 q110 q39 Cash.Proof.z q100 q109 (@Cash.Proof.azr (Scale.R g) q7 q100)
                                                         have q112 := Cash.Proof.left1 _ _ _ _ _ q111 (@Cash.Proof.aj (Scale.R g) q7 q38 q100)
                                                         have q113 := @Cash.Proof.aj (Scale.R g) q7 q37 (Cash.Proof.node q38 q100)
                                                         let q119 := Cash.Proof.node q74 q46
                                                         have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                         have q121 := @Cash.Proof.mulL (Scale.R g) _ q74 q46 q35 q35 q39 (Cash.Proof.node q35 q39) q96 q120 (@Cash.Proof.aj (Scale.R g) q7 q35 q39)
                                                         have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q23) rfl
                                                         have q123 := Cash.Proof.mulL _ _ _ _ _ _ q102 q122 (@Cash.Proof.aj (Scale.R g) q7 q104 q110)
                                                         have q126 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q127 := Cash.Proof.both _ _ _ _ _ _ _ q126 q24 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                         have q131 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q37 (Cash.Proof.node q38 q39))) => have q117 := (fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq q55) =>
                                                           have q60 := (Cash.Proof.heqMul _ _ _ q54 (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59) :); have q66 := (Cash.Proof.heqMul _ _ _ q60 (Cash.Proof.mulL _ _ _ _ _ _ q61 q63 q65) :);
                                                           have q70 := (Cash.Proof.heqMul _ _ _ q66 (Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q69) :); have q114 := (Cash.Proof.hadd _ _ _ _ _ q34 (@Cash.Proof.heqMul _ _ _ q35 _ q60
                                                           (@Cash.Proof.mulL _ _ _ q58 q35 _ q100 _ q18 q98 (@Cash.Proof.ajs _ _ _ q100))) (Cash.Proof.left1 _ _ _ _ _ q112 q113) :);
                                                           have q115 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q108 q114 (@Cash.Proof.both _ _ _ _ q37 _ _ _ _ (@Cash.Proof.both _ _ q104 _ q35 q36 _ _ _
                                                           (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) q21 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) (@Cash.Proof.both _ _ _ q105 q38 q100 _ _ _ (@Cash.Proof.aj _ _ _ q38)
                                                           (@Cash.Proof.cLeaf _ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.azl _ _ _)) :); have q116 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q70 q115
                                                           (@Cash.Proof.both _ _ _ q13 _ q38 _ _ _ (@Cash.Proof.cLeaf _ _ q64 _ _ (@Eq.refl Bool true)) q22 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q116 :) :);
                                                           have q129 := (fun (q118 : Cash.Proof.Holds Cash.Proof.Kind.eq q119) => have q124 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q118 q121) q123 :);
                                                           have q125 := (Cash.Proof.hadd _ _ _ _ _ q34 (@Cash.Proof.heqMul _ _ q119 _ _ q118 (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q14)) (@Cash.Proof.both _ _ q37 _ _ q13 q35 q39 _
                                                           (@Cash.Proof.left1 _ _ q35 q36 _ _ q35 (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q35)) (@Cash.Proof.left0 _ _ q38 q39 q13 _ q39
                                                           (@Cash.Proof.cLeaf _ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q39)) (@Cash.Proof.aj (Scale.R g) q7 q35 q39)) :);
                                                           have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q124 q125 q127 :); (Cash.Proof.hfalse q128 :) :); (Or.elim (Or.imp q49 q52 (And.right q53)) q117 q129 :)
                                                         let q133 := Cash.Proof.node q104 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                         let q134 := Cash.Proof.node q13 q110
                                                         have q136 := Cash.Proof.heqMul _ _ _ q95 (@Cash.Proof.mulL _ _ q74 q58 _ _ _ _ q9 q63 (@Cash.Proof.aj _ _ _ _))
                                                         have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q8) rfl
                                                         have q138 := Cash.Proof.mulL _ _ _ _ _ _ q137 q67 (@Cash.Proof.aj _ _ q36 _)
                                                         have q139 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q95 q101) (Cash.Proof.heqMul _ _ _ q136 q138) (@Cash.Proof.both _ _ q35 q100 q36 _ q37 _ _ (@Cash.Proof.aj _ _ q35 q36)
                                                           (@Cash.Proof.ajs _ _ q100 _) (@Cash.Proof.aj _ _ q37 _))
                                                         have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q23) rfl
                                                         have q142 := Cash.Proof.mulL _ _ _ _ _ _ q103 q141 (@Cash.Proof.aj (Scale.R g) q7 q105 q39)
                                                         have q143 := @Cash.Proof.right1 (Scale.R g) _ q105 q39 q110 Cash.Proof.z q105 q24 (@Cash.Proof.azr (Scale.R g) q7 q105)
                                                         let q144 := Cash.Proof.node q13 q105
                                                         have q145 := @Cash.Proof.left1 (Scale.R g) _ q13 q110 (Cash.Proof.node q105 q39) q105 q144 q143 (@Cash.Proof.aj (Scale.R g) q7 q13 q105)
                                                         have q146 := Cash.Proof.left1 _ _ _ _ _ q145 (@Cash.Proof.aj (Scale.R g) q7 q133 q144)
                                                         have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q12) rfl
                                                         have q154 := Cash.Proof.mulL _ _ _ _ _ _ q137 q153 (@Cash.Proof.aj (Scale.R g) q7 q36 q38)
                                                         have q155 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr (Scale.R g) q7 q104)
                                                         have q156 := @Cash.Proof.left0 (Scale.R g) _ q13 q110 q38 Cash.Proof.z q110 q22 (@Cash.Proof.azl (Scale.R g) q7 q110)
                                                         have q157 := @Cash.Proof.both (Scale.R g) _ q133 q134 q36 q38 q104 q110 (Cash.Proof.node q104 q110) q155 q156 (@Cash.Proof.aj (Scale.R g) q7 q104 q110)
                                                         have q159 := Cash.Proof.both _ _ _ _ _ _ _ q30 q109 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                         have q163 := fun (q132 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q133 q134)) => have q150 := (fun (q135 : Cash.Proof.Holds Cash.Proof.Kind.eq q55) =>
                                                           have q140 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q55 _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59)) (@Cash.Proof.mulL _ _ _ q58 q35 q110 q100 _ q18 q98
                                                           (@Cash.Proof.ajs _ _ q110 q100)) :); have q147 := (Cash.Proof.hadd _ _ _ _ _ q132 (Cash.Proof.heqMul _ _ _ q140 q142) q146 :);
                                                           have q148 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q139 q147 (@Cash.Proof.both _ _ q37 _ q133 q144 _ _ _ (@Cash.Proof.both _ _ q35 q36 q104 _ _ _ _ q30
                                                           (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) (@Cash.Proof.both _ _ _ q100 q13 q105 _ _ _ q69 (@Cash.Proof.cLeaf _ _ q99 _ _
                                                           (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.azl _ _ _)) :); have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ _ _ _
                                                           (@Cash.Proof.heqMul _ _ q55 _ _ q135 (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59)) (Cash.Proof.mulL _ _ _ _ _ _ q61 q63 q65)) q148 (@Cash.Proof.both _ _ _ q38 _ q13 _ _ _
                                                           (@Cash.Proof.cLeaf _ _ q64 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q12 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :);
                                                           (Cash.Proof.hfalse q149 :) :); have q161 := (fun (q151 : Cash.Proof.Holds Cash.Proof.Kind.eq q119) => have q152 := (Cash.Proof.heqMul _ _ _ q151
                                                           (Cash.Proof.mulL _ _ _ _ _ _ q9 q11 q14) :); have q158 := (Cash.Proof.hadd _ _ _ _ _ q132 (Cash.Proof.heqMul _ _ _ q152 q154) q157 :);
                                                           have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q119 q35 _ q151 q121) q158 q159 :); (Cash.Proof.hfalse q160 :) :);
                                                           (Or.elim (Or.imp q49 q52 (And.right q53)) q150 q161 :)
                                                         have q165 := fun (q1 : ¬q4 = qi2) => Or.elim (Or.imp q28 q33 (Cash.Proof.neCases _ _ _ q1)) q131 q163
                                                         exact Classical.byContradiction q165)
theorem seg_comm (t : g.R) : X.seg Y t = Y.seg X (1-t) := by
  (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max t 0) 1) * x + min (max t 0) 1 * y = (1 - min (max (1 - t) 0) 1) * y + min (max (1 - t) 0) 1 * x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : Scale.R g) (q2 : Scale.R g) => q0 q1 q2
      exact Iff.mpr (@Joint.rep_eq g A V X Y _ _ _ _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ t (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _)) (@Joint.rep_seg g A V X Y _ Y X _ _ _
        (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _) (@Joint.rep_X g _ _ _ _ _ _ _ X Y _))) (@Joint.last _ A V X Y (joint X Y) _ q3)); intro _ _)
  rw [show min (max (1-t) 0) 1 = 1 - min (max t 0) 1 by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := 1 - t
                                                         let q3 := max q2 0
                                                         let q4 := min q3 1
                                                         let q5 := max t 0
                                                         let q6 := min q5 1
                                                         let q7 := 1 - q6
                                                         have q9 := @Scale.instIsStrictOrderedRingR g
                                                         let q10 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
                                                         let q11 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                         have q12 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q6) q12
                                                         let q14 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                         let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                         let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                         have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q13 (@Cash.Proof.ajs (Scale.R g) q10 q15 q16)
                                                         have q19 := fun (q8 : min q5 1 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q8
                                                         have q22 := fun (q20 : min q5 1 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q6 _ q16 _ (@Cash.Proof.normOne _ _) q13 (@Cash.Proof.aj _ _ _ q16)) q20
                                                         have q23 := And.right (@Cash.Rules.min_rule (Scale.R g) q10 q5 1)
                                                         let q26 : (Scale.R g) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                         have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q10) q13 (@Cash.Proof.aj (Scale.R g) q10 q26 q16)
                                                         let q28 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                         have q29 := @Cash.Proof.cLeaf (Scale.R g) q10 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q4) q29
                                                         let q31 := Cash.Proof.node q26 q16
                                                         let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                         have q33 := Cash.Proof.normSub _ _ _ _ _ q27 q30 (@Cash.Proof.aj (Scale.R g) q10 q31 q32)
                                                         have q34 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q7) => Cash.Proof.certify _ _ _ _ q33 q25
                                                         have q36 := @Cash.Proof.cLeaf (Scale.R g) q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q37 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                         let q40 : (Scale.R g) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
                                                         let q41 := Cash.Proof.node q40 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                                         have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q4) (Cash.Proof.normNeg _ _ _ q27 q38) (@Cash.Proof.ajs (Scale.R g) q10 q39 q41)
                                                         have q43 := fun (q35 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q4) => Cash.Proof.certify _ _ _ _ q42 q35
                                                         let q45 := Cash.Proof.node q31 q32
                                                         have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q46 (@Cash.Proof.azr (Scale.R g) q10 q15)
                                                         have q48 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 t 0)
                                                         have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (And.left q48)
                                                         let q51 := min q3 1
                                                         have q53 := fun (q50 : q51 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q3 q4 _ q32 _ (@Cash.Proof.normAtom _ _ q3) q30
                                                           (@Cash.Proof.aj _ _ _ q32)) q50
                                                         have q56 := fun (q54 : q51 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q4 q26 q32 _ (@Cash.Proof.normOne (Scale.R g) q10) q30
                                                           (@Cash.Proof.aj _ _ q26 q32)) q54
                                                         have q57 := And.right (@Cash.Rules.min_rule (Scale.R g) q10 q3 1)
                                                         let q59 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                         let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q59) rfl
                                                         have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q28) rfl
                                                         have q63 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj _ _ _ q39)
                                                         have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                                                         have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q14) rfl
                                                         have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj _ _ _ _)
                                                         have q67 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 t 0)
                                                         let q68 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                         have q69 := @Cash.Proof.cLeaf (Scale.R g) q10 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 t) q69
                                                         let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                                         have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q70 (@Cash.Proof.aj (Scale.R g) q10 q15 q71)
                                                         have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 q67
                                                         have q74 := @Cash.Proof.cLeaf (Scale.R g) q10 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q75 := Cash.Proof.both _ _ _ _ _ _ _ q36 q74 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ t q26 q71 _ (@Cash.Proof.normOne (Scale.R g) q10) q70 (@Cash.Proof.aj _ _ q26 q71)) q75
                                                         let q77 := Cash.Proof.node q40 q60
                                                         have q78 := @Cash.Proof.aj (Scale.R g) q10 q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                                         have q79 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q10 q60 q40) q78
                                                         have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q76 q79
                                                         have q81 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
                                                         have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 q81
                                                         have q83 := Cash.Proof.hadd _ _ _ _ _ q73 q82 (@Cash.Proof.right1 _ _ q77 _ _ q15 _ (@Cash.Proof.left1 _ _ q15 q71 _ _ q15 q74 (@Cash.Proof.azr (Scale.R g) q10 q15))
                                                           (@Cash.Proof.aj _ _ q77 q15))
                                                         have q84 := @Cash.Proof.right0 (Scale.R g) _ q40 q60 q26 Cash.Proof.z q60 q36 (@Cash.Proof.azl (Scale.R g) q10 q60)
                                                         let q85 := Cash.Proof.node q60 q16
                                                         have q86 := @Cash.Proof.left0 (Scale.R g) _ q26 q16 q77 q60 q85 q84 (@Cash.Proof.aj (Scale.R g) q10 q60 q16)
                                                         have q87 := @Cash.Proof.aj (Scale.R g) q10 q85 (Cash.Proof.node q32 q15)
                                                         have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 (@Cash.Proof.aj (Scale.R g) q10 q32 q15) q87
                                                         have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps) rfl
                                                         have q95 := Cash.Proof.mulL _ _ _ _ _ _ q94 q62 (@Cash.Proof.aj (Scale.R g) q10 q40 q39)
                                                         have q98 := @Cash.Proof.cLeaf (Scale.R g) q10 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         let q102 := Cash.Proof.node q41 q39
                                                         have q105 := fun (q103 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ t q5 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 t)
                                                           (@Cash.Proof.normNeg _ _ q5 q15 _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q98) (@Cash.Proof.ajs _ _ _ _)) q103
                                                         have q108 := fun (q106 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q5 _ _ _ (@Cash.Proof.normZero (Scale.R g) q10)
                                                           (@Cash.Proof.normNeg _ _ q5 q15 _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q98) (@Cash.Proof.azl _ _ _)) q106
                                                         let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                         have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q10) q70 (@Cash.Proof.aj (Scale.R g) q10 q26 q71)
                                                         have q113 := @Cash.Proof.cLeaf (Scale.R g) q10 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q113
                                                         let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                         have q116 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q26 q115) q71
                                                         have q117 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q26 q115) q116
                                                         have q119 := fun (q111 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q112 q114 q117) q111
                                                         have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q114 (@Cash.Proof.azl (Scale.R g) q10 q115)
                                                         have q123 := fun (q120 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q121 q120
                                                         have q124 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
                                                         have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left q23)
                                                         have q127 := And.left (@Cash.Rules.min_rule (Scale.R g) q10 q3 1)
                                                         have q128 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 q4 q60 q32 _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q30 (@Cash.Proof.aj _ _ q60 q32)) q127
                                                         have q131 := @Cash.Proof.cLeaf (Scale.R g) q10 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q4 q26 q32 _ (@Cash.Proof.normOne (Scale.R g) q10) q30 (@Cash.Proof.aj _ _ q26 q32)) (And.left q57)
                                                         have q142 := @Cash.Proof.cLeaf (Scale.R g) q10 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q143 := Cash.Proof.both _ _ _ _ _ _ _ q36 q142 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q46 (@Cash.Proof.azr (Scale.R g) q10 q60)
                                                         have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q152 (And.left q124)
                                                         have q158 := @Cash.Proof.cLeaf (Scale.R g) q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q159 := Cash.Proof.both _ _ _ _ _ _ _ q158 q29 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         have q169 := And.left (@Cash.Rules.min_rule (Scale.R g) q10 q5 1)
                                                         have q170 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q169
                                                         have q172 := @Cash.Proof.cLeaf (Scale.R g) q10 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q185 := Cash.Proof.both _ _ _ _ _ _ _ q172 q69 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                                                         have q191 := fun (q1 : ¬q4 = q7) => have q149 := (fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q15)) => have q100 := (fun
                                                           (q44 : Cash.Proof.Holds Cash.Proof.Kind.gt q45) => have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q44 q83 q88 :); have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                           (Cash.Proof.heqMul _ _ _ q24 q66) q89 (@Cash.Proof.both _ _ _ _ q85 _ q60 q32 _ (@Cash.Proof.right1 _ _ q60 q16 _ _ q60 q12 (@Cash.Proof.azr _ _ q60))
                                                           (@Cash.Proof.right1 _ _ q32 q15 _ _ q32 (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azr _ _ q32)) (@Cash.Proof.aj _ _ q60 q32)) :); have q92 := (fun
                                                           (q58 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q60 q32)) => have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q58 q63) q90
                                                           (@Cash.Proof.both _ _ _ q39 q60 q32 _ _ _ (@Cash.Proof.cLeaf _ _ q59 _ _ rfl) q29 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q91 :) :);
                                                           have q93 := (Or.resolve_left (Or.imp q53 q56 (And.right q57)) q92 :); have q96 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q93 q95) (Cash.Proof.heqMul _ _ _ q24 q66)
                                                           (@Cash.Proof.both _ _ q40 q39 _ _ q41 _ _ (@Cash.Proof.aj _ _ q40 _) (@Cash.Proof.aj _ _ q39 _) (@Cash.Proof.aj _ _ q41 _)) :);
                                                           have q97 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q96 q44 (@Cash.Proof.both _ _ q41 _ q31 q32 _ _ _ (@Cash.Proof.both _ _ q40 _ q26 q16 _ _ _
                                                           (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q12 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.left0 _ _ q39 _ q32 _ _ q29 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azl _ _ _)) :);
                                                           have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q97 q98 :); (Cash.Proof.hfalse q99 :) :); have q147 := (fun (q101 : Cash.Proof.Holds Cash.Proof.Kind.gt q102) =>
                                                           have q129 := (Cash.Proof.hadd _ _ _ _ _ q101 q128 (@Cash.Proof.both _ _ q41 q39 q60 q32 _ _ _ (@Cash.Proof.left0 _ _ q40 _ q60 q77 _ (@Cash.Proof.aj _ _ q40 q60)
                                                           (@Cash.Proof.aj _ _ q77 _)) q29 (@Cash.Proof.azr _ _ _)) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q126 q129 (@Cash.Proof.both _ _ q26 q16 q77 _ q60 _ q60 q84 q37
                                                           (@Cash.Proof.azr _ _ q60)) :); have q133 := (fun (q125 : Cash.Proof.Holds Cash.Proof.Kind.eq q115) => have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q125 q130 q131 :);
                                                           (Cash.Proof.hfalse q132 :) :); have q134 := (Or.resolve_right (Or.imp q119 q123 (And.right q124)) q133 :); have q138 := (fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                           (Cash.Proof.node q110 (Cash.Proof.leaf ⟨1, 0, 0⟩ q68))) => have q135 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q101 (@Cash.Proof.hadd _ _ _ _ _ _ _ q128 q109
                                                           (@Cash.Proof.left1 _ _ q60 q32 _ _ _ (@Cash.Proof.aj _ _ q32 _) (@Cash.Proof.aj _ _ q60 _))) (@Cash.Proof.both _ _ q41 q39 q60 _ _ _ _ (@Cash.Proof.left0 _ _ q40 _ q60 q77 _
                                                           (@Cash.Proof.aj _ _ q40 q60) (@Cash.Proof.aj _ _ q77 _)) (@Cash.Proof.right0 _ _ q32 _ q39 _ _ q29 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                                                           have q136 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q135 (@Cash.Proof.both _ _ q16 q15 _ _ q77 _ _ (@Cash.Proof.right1 _ _ q77 _ q16 _ q77 q37 (@Cash.Proof.azr _ _ q77))
                                                           (@Cash.Proof.right0 _ _ q110 _ q15 _ _ q98 (@Cash.Proof.azl _ _ _)) q78) :); have q137 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q134 q136
                                                           (@Cash.Proof.both _ _ _ q71 q77 _ _ _ _ (@Cash.Proof.both _ _ q26 q115 q40 q60 _ _ _ q36 q131 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) q74 (@Cash.Proof.azl
                                                           (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q137 :) :); have q145 := (fun (q139 : Cash.Proof.Holds Cash.Proof.Kind.eq q110) =>
                                                           have q141 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (@Cash.Proof.hadd _ _ _ _ q110 _ q16 q139 q24 (@Cash.Proof.right1 _ _ q16 q15 q110 _ q16 (@Cash.Proof.cLeaf _ _ q14 _ _ rfl)
                                                           (@Cash.Proof.azr _ _ q16))) q101 (@Cash.Proof.right0 _ _ q41 q39 q16 q40 _ (@Cash.Proof.right1 _ _ q40 _ q16 _ q40 q37 (@Cash.Proof.azr _ _ q40)) (@Cash.Proof.aj
                                                           (Scale.R g) q10 q40 q39)) :); have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q140 q141 q143 :); (Cash.Proof.hfalse q144 :) :); (Or.elim (Or.imp q105 q108
                                                           (And.right q48)) q138 q145 :) :); (Or.elim (Or.imp q34 q43 (Cash.Proof.neCases _ _ _ q1)) q100 q147 :) :); have q189 := (fun (q150 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) =>
                                                           have q155 := (Cash.Proof.heqMul _ _ _ q150 (@Cash.Proof.mulL _ _ q26 q16 q40 q40 _ q41 q94 q64 (@Cash.Proof.aj _ _ q40 _)) :); have q156 := (Cash.Proof.hadd _ _ _ _ _
                                                           (@Cash.Proof.hpos (Scale.R g) q10 (⟨1, 0, 0⟩) rfl) q155 (@Cash.Proof.right0 _ _ q40 _ q26 _ _ q36 (@Cash.Proof.azl _ _ _)) :); have q166 := (fun
                                                           (q151 : Cash.Proof.Holds Cash.Proof.Kind.gt q45) => have q157 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q156 q151 (@Cash.Proof.right0 _ _ q31 q32 _ q26 _
                                                           (@Cash.Proof.right1 _ _ q26 q16 _ _ q26 q12 (@Cash.Proof.azr _ _ q26)) (@Cash.Proof.aj _ _ q26 q32)) :); have q161 := (fun (q154 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                           (Cash.Proof.node q26 q32)) => have q160 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ _ q40 _ q154 q95) q157 q159 :); (Cash.Proof.hfalse q160 :) :);
                                                           have q162 := (Or.resolve_right (Or.imp q53 q56 (And.right q57)) q161 :); have q163 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q162 q63) q155
                                                           (@Cash.Proof.left0 _ _ q115 q39 q41 _ _ (@Cash.Proof.right0 _ _ q40 _ q115 _ _ (@Cash.Proof.ajs _ _ q115 q40) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q39)) :);
                                                           have q164 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q163 q151 (@Cash.Proof.both _ _ _ q39 q31 q32 q115 _ q115 (@Cash.Proof.both _ _ _ _ q26 q16 q115 _ q115
                                                           (@Cash.Proof.left0 _ _ q40 q115 q26 _ q115 q158 (@Cash.Proof.azl (Scale.R g) q10 q115)) q12 (@Cash.Proof.azr _ _ q115)) q29 (@Cash.Proof.azr _ _ q115)) :);
                                                           have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q153 q164 q113 :); (Cash.Proof.hfalse q165 :) :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q156 q170
                                                           (@Cash.Proof.right0 _ _ q16 q15 _ _ q15 q12 (@Cash.Proof.azl _ _ q15)) :); have q174 := (fun (q168 : Cash.Proof.Holds Cash.Proof.Kind.eq q110) =>
                                                           have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q168 q171 q172 :); (Cash.Proof.hfalse q173 :) :); have q175 := (Or.resolve_right (Or.imp q105 q108 (And.right q48)) q174 :);
                                                           have q177 := (Cash.Proof.hadd _ _ _ _ _ q128 q150 (@Cash.Proof.left0 _ _ q60 q32 q31 _ _ (@Cash.Proof.right0 _ _ q26 q16 q60 _ _ (@Cash.Proof.ajs _ _ q60 q26)
                                                           (@Cash.Proof.aj _ _ _ q16)) (@Cash.Proof.aj _ _ _ q32)) :); have q187 := (fun (q167 : Cash.Proof.Holds Cash.Proof.Kind.gt q102) =>
                                                           have q178 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q177 q167 (@Cash.Proof.both _ _ _ q32 q41 q39 q60 _ q60 (@Cash.Proof.both _ _ _ q16 q40 _ q60 _ q60
                                                           (@Cash.Proof.left0 _ _ q26 q60 q40 _ q60 q36 (@Cash.Proof.azl (Scale.R g) q10 q60)) q37 (@Cash.Proof.azr (Scale.R g) q10 q60)) q142 (@Cash.Proof.azr (Scale.R g) q10 q60)) :);
                                                           have q180 := (fun (q176 : Cash.Proof.Holds Cash.Proof.Kind.eq q115) => have q179 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q176 q178 q131 :); (Cash.Proof.hfalse q179 :) :);
                                                           have q181 := (Or.resolve_right (Or.imp q119 q123 (And.right q124)) q180 :); have q182 := (Cash.Proof.hadd _ _ _ _ _ q181 q170 (@Cash.Proof.both _ _ _ q71 q16 q15 _ _ _
                                                           (@Cash.Proof.aj _ _ _ q16) (@Cash.Proof.ajs _ _ q71 q15) (@Cash.Proof.aj _ _ _ _)) :); have q183 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q167 q182
                                                           (@Cash.Proof.both _ _ q41 q39 _ _ q115 _ _ (@Cash.Proof.both _ _ q40 _ _ q16 q115 _ q115 (@Cash.Proof.right0 _ _ q26 q115 q40 _ q115 q158 (@Cash.Proof.azl (Scale.R g) q10 q115)) q12
                                                           (@Cash.Proof.azr _ _ q115)) (@Cash.Proof.aj _ _ q39 _) (@Cash.Proof.aj _ _ q115 _)) :); have q184 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q128 q183
                                                           (@Cash.Proof.both _ _ q60 q32 q115 _ _ _ _ q113 (@Cash.Proof.right0 _ _ q39 _ q32 _ _ q142 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azl _ _ _)) :);
                                                           have q186 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q175 q184 q185 :); (Cash.Proof.hfalse q186 :) :); (Or.elim (Or.imp q34 q43 (Cash.Proof.neCases _ _ _ q1)) q166 q187 :) :);
                                                           (Or.elim (Or.imp q19 q22 (And.right q23)) q149 q189 :)
                                                         exact Classical.byContradiction q191)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := min (max t 0) 1
   let q3 := 1 - q2
   let q4 := q3 * qi1
   let q5 := q4 + q2 * qi2
   let q6 := (1 - q3) * qi2 + q4
   have q8 := @Scale.instIsStrictOrderedRingR g
   let q9 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q2) q10
   have q12 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q9) q11 q12
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q9) (Cash.Proof.normNeg _ _ _ q13 q16) (@Cash.Proof.right0 _ _ _ _ _ _ _ q14 (@Cash.Proof.azl _ _ _))
   have q18 := @Cash.Proof.epsL (Scale.R g) q9 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q18) rfl
   have q20 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom (Scale.R g) q9 qi2) q19
   have q21 := @Cash.Proof.epsL (Scale.R g) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q21) rfl
   have q24 := @Cash.Proof.aj (Scale.R g) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)))
   have q25 := Cash.Proof.normMul _ _ _ _ _ q13 (@Cash.Proof.normAtom (Scale.R g) q9 qi1) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
   have q26 := Cash.Proof.normAdd _ _ _ _ _ q20 q25 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q27 := Cash.Proof.normAdd _ _ _ _ _ q25 (@Cash.Proof.normMul _ _ q2 qi2 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q9 q2) (@Cash.Proof.normAtom (Scale.R g) q9 qi2) q19) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
     (@Cash.Proof.aj _ _ _ _))
   have q28 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre q2 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := @Cash.Proof.cLeaf (Scale.R g) q9 (Cash.Proof.pre q2 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q32 := Cash.Proof.both _ _ _ _ _ _ _ q28 q31 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z)
   have q33 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q27 q32) q32
   have q34 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q33 q7
   have q37 := fun (q35 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q5 q6 _ _ _ q27 (@Cash.Proof.normNeg _ _ q6 _ _ q26 q32) q32) q35
   have q39 := @Cash.Proof.mzl (Scale.R g) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q40 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q9) q39
   have q42 := fun (q38 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q41 := (Cash.Proof.hadd _ _ _ _ _ q38 q40 (@Cash.Proof.azl (Scale.R g) q9 Cash.Proof.z) :); (Cash.Proof.hfalse q41 :)
   have q45 := fun (q1 : ¬q5 = q6) => have q43 := (Or.resolve_left (Or.imp q34 q37 (Cash.Proof.neCases _ _ _ q1)) q42 :); have q44 := (Cash.Proof.hadd _ _ _ _ _ q43 (@Cash.Proof.hz (Scale.R g) q9) (@Cash.Proof.azl
     (Scale.R g) q9 Cash.Proof.z) :); (Cash.Proof.hfalse q44 :)
   exact Classical.byContradiction q45)

/-! ## Traces and constants -/

@[simp] theorem tr_const (a : g.R) : (V.const a).tr = a * V.mass := by (suffices q0 : ∀ (x y : Scale.R g), a = a * 1 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @Joint.rep_const g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair 0 0 (joint 0 0) a
                                                                           have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair 0 0 (joint 0 0)
                                                                           have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                           exact Joint.stat_eq _ (Joint.stat_tr _ q1) (Joint.stat_mul _ a q2) (@Joint.last _ A V 0 0 (joint 0 0) _ q5)); intro _ _); 
                                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                                         have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                         let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                         have q5 := @Cash.Proof.epsR (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                                                                                         have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.normOne (Scale.R g) q4) q6
                                                                                         have q8 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q8
                                                                                         have q11 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt a (a * 1)) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q9 q8) q2
                                                                                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (Cash.Proof.normNeg _ _ _ q7 q8) q8
                                                                                         have q14 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt (a * 1) a) => Cash.Proof.certify _ _ _ _ q13 q12
                                                                                         have q16 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                         have q17 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q16
                                                                                         have q19 := fun (q15 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q18 := (Cash.Proof.hadd _ _ _ _ _ q15 q17
                                                                                           (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q18 :)
                                                                                         have q22 := fun (q1 : ¬a = a * 1) => have q20 := (Or.resolve_left (Or.imp q11 q14 (Cash.Proof.neCases _ _ _ q1)) q19 :);
                                                                                           have q21 := (Cash.Proof.hadd _ _ _ _ _ q20 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :);
                                                                                           (Cash.Proof.hfalse q21 :)
                                                                                         exact Classical.byContradiction q22)
@[simp] theorem pair_const (a : g.R) : X.pair (V.const a) = a * X.tr := by (suffices q0 : ∀ (x y : Scale.R g), x * a = a * x from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                               have q2 := @Joint.rep_const g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X) a
                                                                               have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                               exact Joint.stat_eq _ (Joint.stat_pair _ q1 q2) (Joint.stat_mul _ a (Joint.stat_tr _ q1)) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 _
                                                                                    have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                    let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                    have q5 := @Cash.Proof.epsR (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q5) rfl
                                                                                    have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q6
                                                                                    have q8 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                    have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q8) rfl
                                                                                    have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) (@Cash.Proof.normAtom (Scale.R g) q4 a) q9
                                                                                    have q11 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q10 q11) q11
                                                                                    have q13 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * a) (a * qi1)) => Cash.Proof.certify _ _ _ _ q12 q2
                                                                                    have q16 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt (a * qi1) (qi1 * a)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q10
                                                                                      (@Cash.Proof.normNeg _ _ _ _ _ q7 q11) q11) q14
                                                                                    have q18 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q19 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q18
                                                                                    have q21 := fun (q17 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q20 := (Cash.Proof.hadd _ _ _ _ _ q17 q19 (@Cash.Proof.azl
                                                                                      (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q20 :)
                                                                                    have q24 := fun (q1 : ¬qi1 * a = a * qi1) => have q22 := (Or.resolve_left (Or.imp q13 q16 (Cash.Proof.neCases _ _ _ q1)) q21 :);
                                                                                      have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q23 :)
                                                                                    exact Classical.byContradiction q24)
@[simp] theorem const_pair (a : g.R) : (V.const a).pair X = a * X.tr := by (suffices q0 : ∀ (x y : Scale.R g), a * x = a * x from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @Joint.rep_const g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X) a
                                                                               have q2 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                               have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                               exact Joint.stat_eq _ (Joint.stat_pair _ q1 q2) (Joint.stat_mul _ a (Joint.stat_tr _ q2)) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 _
                                                                                    have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                    let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                    have q5 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q5) rfl
                                                                                    have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q6
                                                                                    have q8 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q9 := Cash.Proof.normSub _ _ _ _ _ q7 (@Cash.Proof.normNeg _ _ _ _ _ q7 (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q8
                                                                                    have q10 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (a * qi1) (a * qi1)) => Cash.Proof.certify _ _ _ _ q9 q2
                                                                                    have q12 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                    have q13 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q12
                                                                                    have q15 := fun (q11 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q14 := (Cash.Proof.hadd _ _ _ _ _ q11 q13 (@Cash.Proof.azl
                                                                                      (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q14 :)
                                                                                    have q18 := fun (q1 : ¬a * qi1 = a * qi1) => have q16 := (Or.resolve_left (Or.imp q10 q10 (Cash.Proof.neCases _ _ _ q1)) q15 :);
                                                                                      have q17 := (Cash.Proof.hadd _ _ _ _ _ q16 (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q17 :)
                                                                                    exact Classical.byContradiction q18)
@[simp] theorem tr_add : (X+Y).tr = X.tr + Y.tr := by (suffices q0 : ∀ (x y : Scale.R g), x + y = x + y from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                          have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                          have q3 := Joint.stat_add _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
                                                          have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                          exact Joint.stat_eq _ (Joint.stat_tr _ (Joint.rep_add _ q1 q2)) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 qi2
                                                                 have q3 := @Scale.instIsStrictOrderedRingR g
                                                                 let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                 have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                 have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                                   (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.ajs _ _ _ _))
                                                                   (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) q7
                                                                 have q9 := fun (q2 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + qi2) (qi1 + qi2)) => Cash.Proof.certify _ _ _ _ q8 q2
                                                                 have q11 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                 have q12 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q11
                                                                 have q14 := fun (q10 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q13 := (Cash.Proof.hadd _ _ _ _ _ q10 q12 (@Cash.Proof.azl
                                                                   (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q13 :)
                                                                 have q17 := fun (q1 : ¬qi1 + qi2 = qi1 + qi2) => have q15 := (Or.resolve_left (Or.imp q9 q9 (Cash.Proof.neCases _ _ _ q1)) q14 :); have q16 := (Cash.Proof.hadd _ _ _ _ _ q15
                                                                   (@Cash.Proof.hz (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q16 :)
                                                                 exact Classical.byContradiction q17)
@[simp] theorem tr_shift (a : g.R) : (X.shift a).tr = X.tr + a * V.mass := by (suffices q0 : ∀ (x y : Scale.R g), x + a = x + a * 1 from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                                  have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                                  have q3 := Joint.stat_add _ (Joint.stat_tr _ q1) (Joint.stat_mul _ a q2)
                                                                                  have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                                                  exact Joint.stat_eq _ (Joint.stat_tr _ (Joint.rep_shift _ a q1)) q3 (@Joint.last _ A V X X (joint X X) _ q6)); intro _ _); 
                                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1 _
                                                                                       let q2 := qi1 + a * 1
                                                                                       have q4 := @Scale.instIsStrictOrderedRingR g
                                                                                       let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                                       have q6 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                       have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                                       have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.normOne (Scale.R g) q5) q7
                                                                                       have q9 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                         (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                       have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q8 q9
                                                                                       have q11 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q12 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                       have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                       have q14 := Cash.Proof.normSub _ _ _ _ _ q10 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom
                                                                                         (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) q9) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                                                                         (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))) q13
                                                                                       have q15 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + a) q2) => Cash.Proof.certify _ _ _ _ q14 q3
                                                                                       have q18 := fun (q16 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (qi1 + a)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _
                                                                                         (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) q9)
                                                                                         (@Cash.Proof.normNeg _ _ q2 _ _ q10 q13) q13) q16
                                                                                       have q20 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                       have q21 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q20
                                                                                       have q23 := fun (q19 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q22 := (Cash.Proof.hadd _ _ _ _ _ q19 q21
                                                                                         (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q22 :)
                                                                                       have q26 := fun (q1 : ¬qi1 + a = q2) => have q24 := (Or.resolve_left (Or.imp q15 q18 (Cash.Proof.neCases _ _ _ q1)) q23 :);
                                                                                         have q25 := (Cash.Proof.hadd _ _ _ _ _ q24 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q25 :)
                                                                                       exact Classical.byContradiction q26)
@[simp] theorem tr_smul (t : g.R) : (t • X).tr = max t 0 * X.tr := by (suffices q0 : ∀ (x y : Scale.R g), max t 0 * x = max t 0 * x from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                          have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                                          exact Joint.stat_eq _ (Joint.stat_tr _ (Joint.rep_smul _ t q1)) (Joint.stat_mul _ (max t 0) (Joint.stat_tr _ q1)) (@Joint.last _ A V X X
                                                                            (joint X X) _ q4)); intro _ _); 
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1 _
                                                                               let q2 := max t 0 * qi1
                                                                               have q4 := @Scale.instIsStrictOrderedRingR g
                                                                               let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                               have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q6) rfl
                                                                               have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (max t 0)) (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q7
                                                                               have q9 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q10 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q8 q9) q9
                                                                               have q11 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q2) => Cash.Proof.certify _ _ _ _ q10 q3
                                                                               have q13 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                               have q14 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q13
                                                                               have q16 := fun (q12 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q15 := (Cash.Proof.hadd _ _ _ _ _ q12 q14 (@Cash.Proof.azl
                                                                                 (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q15 :)
                                                                               have q19 := fun (q1 : ¬q2 = q2) => have q17 := (Or.resolve_left (Or.imp q11 q11 (Cash.Proof.neCases _ _ _ q1)) q16 :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q17
                                                                                 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q18 :)
                                                                               exact Classical.byContradiction q19)
set_option maxHeartbeats 4000000 in
theorem tr_seg {t : g.R} (h : 0 ≤ t) (k : t ≤ 1) : (X.seg Y t).tr = (1-t)*X.tr + t*Y.tr :=
  by (suffices q0 : ∀ (x y : Scale.R g), (1 - min (max t 0) 1) * x + min (max t 0) 1 * y = (1 - t) * x + t * y from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.stat_add _ (Joint.stat_mul _ (1 - t) (Joint.stat_tr _ q1)) (Joint.stat_mul _ t (Joint.stat_tr _ q2))
         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
         exact Joint.stat_eq _ (@Joint.stat_tr g A V X Y _ _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ t (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _))) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := max t 0
                let q3 := min q2 1
                let q4 := (1 - q3) * qi1 + q3 * qi2
                let q5 := (1 - t) * qi1 + t * qi2
                have q7 := @Scale.instIsStrictOrderedRingR g
                let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                let q9 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q8 q9) rfl
                let q11 := Cash.Proof.pre t 1 Cash.Proof.eps
                have q12 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q11)
                have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                have q14 := Cash.Proof.mulL _ _ _ _ _ _ q10 q13 (@Cash.Proof.aj _ _ _ _)
                have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
                  (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q14
                have q16 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q11)
                have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q17
                let q19 := Cash.Proof.pre qi1 1 q11
                let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                let q21 := Cash.Proof.pre qi2 1 q11
                let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                have q24 := @Cash.Proof.aj (Scale.R g) q8 q23 (Cash.Proof.node q20 q22)
                have q25 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q20 q22) q24
                let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
                have q27 := @Cash.Proof.cLeaf (Scale.R g) q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q27
                let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                have q30 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29
                have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q8) q28 q30
                have q32 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q9)
                have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                let q34 := Cash.Proof.pre q3 1 q9
                let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                have q36 := Cash.Proof.mulL _ _ _ _ _ _ q10 q33 (@Cash.Proof.aj (Scale.R g) q8 q23 q35)
                have q37 := Cash.Proof.normMul _ _ _ _ _ q31 (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q36
                have q38 := @Cash.Proof.epsL (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q38) rfl
                have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q39
                have q41 := Cash.Proof.normAdd _ _ _ _ _ q37 q40 (@Cash.Proof.left1 _ _ q23 q35 _ _ _ (@Cash.Proof.aj _ _ q35 _) (@Cash.Proof.aj _ _ q23 _))
                have q42 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q43 := @Cash.Proof.cLeaf (Scale.R g) q8 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q44 := Cash.Proof.pre q3 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                have q45 := @Cash.Proof.cLeaf (Scale.R g) q8 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q46 := Cash.Proof.both _ _ _ _ _ _ _ q43 q45 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q47 := Cash.Proof.both _ _ _ _ _ _ _ q42 q46 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q48 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q15 q18 q25) (Cash.Proof.normNeg _ _ _ q41 q47) (@Cash.Proof.both _ _ q23 _ _ _ _ _ _ q42 (@Cash.Proof.both _ _ q20 q22 _ _ _ _ _
                  (@Cash.Proof.aj _ _ q20 _) (@Cash.Proof.aj _ _ q22 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.azl _ _ _))
                have q49 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q48 q6
                have q51 := @Cash.Proof.cLeaf (Scale.R g) q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q52 := @Cash.Proof.cLeaf (Scale.R g) q8 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q54 := Cash.Proof.both _ _ _ _ _ _ _ q42 q53 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q55 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q15 q18 q25) q54
                have q56 := Cash.Proof.normSub _ _ _ _ _ q41 q55 (@Cash.Proof.both _ _ q23 _ _ _ _ _ _ q42 (@Cash.Proof.both _ _ q35 _ _ _ _ _ _ (@Cash.Proof.ajs _ _ q35 _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                  (@Cash.Proof.azl _ _ _))
                have q57 := fun (q50 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ q56 q50
                let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                let q60 := Cash.Proof.node q20 q59
                let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                let q63 := Cash.Proof.pre q2 1 Cash.Proof.eps
                have q64 := @Cash.Proof.cLeaf (Scale.R g) q8 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q2) q64
                let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) q65 (@Cash.Proof.aj (Scale.R g) q8 q66 q67)
                have q70 := fun (q62 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q68 q62
                have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q65 (@Cash.Proof.azl (Scale.R g) q8 q67)
                have q74 := fun (q71 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 q71
                have q75 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 t 0)
                let q77 := Cash.Proof.node q66 q67
                let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                let q81 := Cash.Proof.node q79 q80
                have q82 := And.left (@Cash.Rules.min_rule (Scale.R g) q8 q2 1)
                have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q29 _ (@Cash.Proof.normAtom (Scale.R g) q8 q2) q28 (@Cash.Proof.ajs _ _ _ q29)) q82
                have q85 := @Cash.Proof.cLeaf (Scale.R g) q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q86 := Cash.Proof.both _ _ _ _ _ _ _ q27 q85 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                have q88 := Cash.Proof.mulL _ _ _ _ _ _ q39 q87 (@Cash.Proof.ajs _ _ _ _)
                have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                have q91 := Cash.Proof.mulL _ _ _ _ _ _ q90 q13 (@Cash.Proof.ajs (Scale.R g) q8 q59 q20)
                have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q19) rfl
                have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q34) rfl
                have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj _ _ _ q35)
                let q100 := Cash.Proof.node q29 q66
                have q101 := @Cash.Proof.cLeaf (Scale.R g) q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) q101
                have q103 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q80
                have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q8) q102 q103
                have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 k
                have q108 := fun (q106 : min q2 1 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q29 _ (@Cash.Proof.normAtom (Scale.R g) q8 q2) q28 (@Cash.Proof.ajs _ _ _ q29)) q106
                have q111 := fun (q109 : min q2 1 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q109
                have q112 := And.right (@Cash.Rules.min_rule (Scale.R g) q8 q2 1)
                let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                let q115 := Cash.Proof.node q29 q114
                have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q26) rfl
                have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q63) rfl
                have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj (Scale.R g) q8 q79 q67)
                have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q11) rfl
                have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q63) rfl
                have q121 := Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj (Scale.R g) q8 q80 q114)
                have q122 := @Cash.Proof.right0 (Scale.R g) _ q80 q114 q66 Cash.Proof.z q114 q101 (@Cash.Proof.azl (Scale.R g) q8 q114)
                have q123 := @Cash.Proof.left1 (Scale.R g) _ q29 q66 (Cash.Proof.node q80 q114) q114 q115 q122 (@Cash.Proof.aj (Scale.R g) q8 q29 q114)
                have q125 := @Cash.Proof.cLeaf (Scale.R g) q8 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q126 := Cash.Proof.both _ _ _ _ _ _ _ q27 q125 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q8 Cash.Proof.eps) rfl
                let q131 : (Scale.R g) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
                have q132 := Cash.Proof.mulL _ _ _ _ _ _ q130 q116 (@Cash.Proof.aj (Scale.R g) q8 q131 q79)
                have q134 := @Cash.Proof.cLeaf (Scale.R g) q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q135 := Cash.Proof.both _ _ _ _ _ _ _ q134 q85 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                let q142 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q29
                have q143 := Cash.Proof.left1 _ _ _ _ _ q64 (@Cash.Proof.azr (Scale.R g) q8 q29)
                have q145 := @Cash.Proof.cLeaf (Scale.R g) q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q146 := Cash.Proof.both _ _ _ _ _ _ _ q145 q27 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q150 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q19)
                have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q150 rfl
                have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ _ qi1 q63 q11 _ 1 (@Cash.Proof.preR _ _ t q63 _ q63 1 (@Cash.Proof.epsR (Scale.R g) q8 q63))) rfl
                let q153 := Cash.Proof.pre q3 1 q19
                let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q153
                let q155 := Cash.Proof.pre t 1 q63
                let q156 := Cash.Proof.pre qi1 1 q155
                let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                have q158 := Cash.Proof.mulL _ _ _ _ _ _ q151 q152 (@Cash.Proof.ajs (Scale.R g) q8 q154 q157)
                have q159 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q21)
                have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
                have q161 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q63)
                have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qi2 _ _ _ 1 q161) rfl
                let q163 := Cash.Proof.pre q3 1 q21
                let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
                let q165 := Cash.Proof.pre qi2 1 q155
                let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q165
                have q167 := Cash.Proof.mulL _ _ _ _ _ _ q160 q162 (@Cash.Proof.aj (Scale.R g) q8 q164 q166)
                have q168 := Cash.Proof.mulR _ _ _ _ _ _ q158 q167 (@Cash.Proof.aj _ _ _ _)
                have q169 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q63)
                have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q169 rfl
                let q171 := Cash.Proof.pre qi1 1 q63
                let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q171
                have q173 := Cash.Proof.mulL _ _ _ _ _ _ q90 q170 (@Cash.Proof.ajs (Scale.R g) q8 q59 q172)
                let q174 := Cash.Proof.node q172 q59
                let q175 := Cash.Proof.node q157 q154
                let q176 := Cash.Proof.node q164 q166
                let q177 := Cash.Proof.node q175 q176
                have q178 := Cash.Proof.mulR _ _ _ _ _ _ q173 q168 (@Cash.Proof.ajs (Scale.R g) q8 q174 q177)
                have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q156) (@Eq.refl Bool true)
                have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q153) (@Eq.refl Bool true)
                let q182 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
                let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q153
                have q184 := Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj (Scale.R g) q8 q182 q183)
                have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q163) (@Eq.refl Bool true)
                have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q165) (@Eq.refl Bool true)
                let q187 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
                let q188 := Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                have q189 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj (Scale.R g) q8 q187 q188)
                let q190 := Cash.Proof.node q182 q183
                let q191 := Cash.Proof.node q187 q188
                have q192 := Cash.Proof.mulL _ _ _ _ _ _ q184 q189 (@Cash.Proof.aj (Scale.R g) q8 q190 q191)
                have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q171) (@Eq.refl Bool true)
                let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
                have q195 := Cash.Proof.mulL _ _ _ _ _ _ q193 q94 (@Cash.Proof.aj (Scale.R g) q8 q194 q35)
                let q196 := Cash.Proof.node q190 q191
                let q197 := Cash.Proof.node q194 q35
                have q198 := Cash.Proof.mulL _ _ _ _ _ _ q192 q195 (@Cash.Proof.aj (Scale.R g) q8 q196 q197)
                have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q200 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 t) q199 (@Cash.Proof.azr (Scale.R g) q8 q66)
                have q201 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q200 h
                have q203 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 t 0)
                have q204 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 t q114 q80 _ (@Cash.Proof.normAtom (Scale.R g) q8 q2) q102 (@Cash.Proof.ajs _ _ q114 q80)) q203
                have q205 := Cash.Proof.both _ _ _ _ _ _ _ q101 q125 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q206 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q8 Cash.Proof.eps)
                have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q206) rfl
                have q208 := Cash.Proof.mulL _ _ _ _ _ _ q207 q152 (@Cash.Proof.aj _ _ _ q157)
                have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi2 _ _ _ 1 q206) rfl
                have q210 := Cash.Proof.mulL _ _ _ _ _ _ q209 q162 (@Cash.Proof.ajs _ _ _ q166)
                let q211 := Cash.Proof.pre t 2 Cash.Proof.eps
                let q212 := Cash.Proof.pre qi1 1 q211
                let q213 := Cash.Proof.leaf ⟨0, 1, 0⟩ q212
                let q214 := Cash.Proof.node q213 q157
                let q215 := Cash.Proof.pre qi2 1 q211
                let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
                let q217 := Cash.Proof.node q166 q216
                have q218 := Cash.Proof.mulR _ _ _ _ _ _ q208 q210 (@Cash.Proof.aj (Scale.R g) q8 q214 q217)
                have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                have q220 := Cash.Proof.mulL _ _ _ _ _ _ q219 q170 (@Cash.Proof.ajs _ _ _ q172)
                let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                let q222 := Cash.Proof.node q172 q221
                have q223 := @Cash.Proof.ajs (Scale.R g) q8 q222 (Cash.Proof.node q214 q217)
                have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qi2 _ _ _ 1 q161) rfl
                have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR _ _ q3 q63 _ _ 1 (@Cash.Proof.preR _ _ qi2 q63 _ q63 1 (@Cash.Proof.epsR (Scale.R g) q8 q63))) rfl
                let q227 := Cash.Proof.pre qi2 1 q63
                let q228 := Cash.Proof.pre q3 1 q227
                let q229 := Cash.Proof.leaf ⟨1, 0, 0⟩ q228
                have q230 := Cash.Proof.mulR _ _ _ _ _ _ q225 q226 (@Cash.Proof.ajs (Scale.R g) q8 q166 q229)
                have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q161) rfl
                have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q169) rfl
                let q233 := Cash.Proof.pre q3 1 q171
                let q234 := Cash.Proof.leaf ⟨0, 1, 0⟩ q233
                have q235 := Cash.Proof.mulR _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj (Scale.R g) q8 q157 q234)
                have q236 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.node q157 q234) (Cash.Proof.node q229 q166)
                have q238 := @Cash.Proof.aLeaf (Scale.R g) q8 q156 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                let q239 := Cash.Proof.leaf ⟨2, 0, 0⟩ q156
                have q240 := Cash.Proof.left1 _ _ _ _ _ q238 (@Cash.Proof.aj (Scale.R g) q8 q213 q239)
                let q241 := Cash.Proof.node q213 q239
                have q242 := Cash.Proof.right0 _ _ _ _ _ q240 (@Cash.Proof.aj (Scale.R g) q8 q241 q234)
                have q243 := @Cash.Proof.aLeaf (Scale.R g) q8 q165 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                let q244 := Cash.Proof.leaf ⟨0, 2, 0⟩ q165
                have q245 := Cash.Proof.left0 _ _ _ _ _ q243 (@Cash.Proof.aj (Scale.R g) q8 q244 q216)
                let q246 := Cash.Proof.node q244 q216
                have q247 := Cash.Proof.right1 _ _ _ _ _ q245 (@Cash.Proof.aj (Scale.R g) q8 q229 q246)
                let q248 := Cash.Proof.node q241 q234
                let q249 := Cash.Proof.node q229 q246
                have q250 := Cash.Proof.both _ _ _ _ _ _ _ q242 q247 (@Cash.Proof.aj (Scale.R g) q8 q248 q249)
                let q251 := Cash.Proof.node q248 q249
                have q252 := Cash.Proof.left0 _ _ _ _ _ q250 (@Cash.Proof.aj (Scale.R g) q8 q251 q222)
                have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q206) rfl
                have q254 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q63)
                have q255 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q254) (@Eq.refl Bool true)
                have q256 := Cash.Proof.mulR _ _ _ _ _ _ q253 q255 (@Cash.Proof.aj _ _ _ q182)
                have q257 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q11)
                have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q257) rfl
                have q259 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q63)
                have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q259) rfl
                let q261 := Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                have q262 := Cash.Proof.mulR _ _ _ _ _ _ q258 q260 (@Cash.Proof.ajs (Scale.R g) q8 q154 q261)
                have q263 := Cash.Proof.mulL _ _ _ _ _ _ q256 q262 (@Cash.Proof.aj _ _ _ _)
                have q264 := Cash.Proof.preL qi2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q11)
                have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q264) rfl
                have q266 := Cash.Proof.preL qi2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q63)
                have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q266) rfl
                let q268 := Cash.Proof.leaf ⟨0, 1, 0⟩ q228
                have q269 := Cash.Proof.mulR _ _ _ _ _ _ q265 q267 (@Cash.Proof.aj (Scale.R g) q8 q164 q268)
                have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qi2 _ _ _ 1 q206) rfl
                have q271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi2 _ _ _ 1 q254) rfl
                let q272 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
                have q273 := Cash.Proof.mulR _ _ _ _ _ _ q270 q271 (@Cash.Proof.ajs (Scale.R g) q8 q272 q188)
                let q274 := Cash.Proof.node q188 q272
                let q275 := Cash.Proof.node q164 q268
                have q276 := Cash.Proof.mulL _ _ _ _ _ _ q273 q269 (@Cash.Proof.ajs (Scale.R g) q8 q274 q275)
                have q277 := Cash.Proof.mulL _ _ _ _ _ _ q263 q276 (@Cash.Proof.aj _ _ _ _)
                have q278 := @Cash.Proof.cLeaf (Scale.R g) q8 q228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q279 := @Cash.Proof.right1 (Scale.R g) _ q164 q268 q229 Cash.Proof.z q164 q278 (@Cash.Proof.azr (Scale.R g) q8 q164)
                have q280 := @Cash.Proof.aLeaf (Scale.R g) q8 q165 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q281 := @Cash.Proof.cLeaf (Scale.R g) q8 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q282 := @Cash.Proof.both (Scale.R g) _ q244 q216 q188 q272 q166 Cash.Proof.z q166 q280 q281 (@Cash.Proof.azr (Scale.R g) q8 q166)
                have q283 := @Cash.Proof.both (Scale.R g) _ q229 q246 q275 q274 q164 q166 q176 q279 q282 (@Cash.Proof.aj (Scale.R g) q8 q164 q166)
                have q284 := @Cash.Proof.cLeaf (Scale.R g) q8 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q285 := @Cash.Proof.right0 (Scale.R g) _ q261 q154 q234 Cash.Proof.z q154 q284 (@Cash.Proof.azl (Scale.R g) q8 q154)
                have q286 := @Cash.Proof.cLeaf (Scale.R g) q8 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q287 := @Cash.Proof.aLeaf (Scale.R g) q8 q156 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q212
                have q289 := @Cash.Proof.both (Scale.R g) _ q213 q239 q288 q182 Cash.Proof.z q157 q157 q286 q287 (@Cash.Proof.azl (Scale.R g) q8 q157)
                have q290 := Cash.Proof.both _ _ _ _ _ _ _ q289 q285 (@Cash.Proof.aj (Scale.R g) q8 q157 q154)
                have q291 := Cash.Proof.both _ _ _ _ _ _ _ q290 q283 (@Cash.Proof.aj (Scale.R g) q8 q175 q176)
                let q292 := Cash.Proof.node q288 q182
                have q293 := @Cash.Proof.left0 (Scale.R g) _ q251 q222 (Cash.Proof.node (Cash.Proof.node q292 (Cash.Proof.node q261 q154)) (Cash.Proof.node q275 q274)) q177 (Cash.Proof.node q177 q222) q291 (@Cash.Proof.aj
                  (Scale.R g) q8 q177 q222)
                have q295 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q63)
                have q296 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q295 rfl
                let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                let q298 := Cash.Proof.leaf ⟨0, 1, 0⟩ q227
                have q299 := Cash.Proof.mulL _ _ _ _ _ _ q39 q296 (@Cash.Proof.ajs (Scale.R g) q8 q297 q298)
                have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q21) rfl
                have q303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q227) (@Eq.refl Bool true)
                let q304 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ q227
                have q306 := Cash.Proof.mulL _ _ _ _ _ _ q302 q303 (@Cash.Proof.aj (Scale.R g) q8 q304 q305)
                have q307 := @Cash.Proof.right0 (Scale.R g) _ q304 q305 q22 Cash.Proof.z q305 q52 (@Cash.Proof.azl (Scale.R g) q8 q305)
                let q308 := Cash.Proof.node q305 q61
                have q309 := @Cash.Proof.left0 (Scale.R g) _ q22 q61 (Cash.Proof.node q304 q305) q305 q308 q307 (@Cash.Proof.aj (Scale.R g) q8 q305 q61)
                have q310 := Cash.Proof.left1 _ _ _ _ _ q309 (@Cash.Proof.aj (Scale.R g) q8 q60 q308)
                have q313 := @Cash.Proof.cLeaf (Scale.R g) q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q314 := @Cash.Proof.left1 (Scale.R g) _ q172 q221 q20 Cash.Proof.z q172 q313 (@Cash.Proof.azr (Scale.R g) q8 q172)
                have q315 := @Cash.Proof.right0 (Scale.R g) _ q20 q59 q222 q172 q174 q314 (@Cash.Proof.aj (Scale.R g) q8 q172 q59)
                have q316 := @Cash.Proof.left1 (Scale.R g) _ q177 q222 q60 q174 (Cash.Proof.node q177 q174) q315 (@Cash.Proof.aj (Scale.R g) q8 q177 q174)
                have q318 := @Cash.Proof.cLeaf (Scale.R g) q8 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q319 := @Cash.Proof.cLeaf (Scale.R g) q8 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q320 := @Cash.Proof.both (Scale.R g) _ q182 q183 q157 q154 Cash.Proof.z Cash.Proof.z Cash.Proof.z q318 q319 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q321 := @Cash.Proof.cLeaf (Scale.R g) q8 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q322 := @Cash.Proof.cLeaf (Scale.R g) q8 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q323 := @Cash.Proof.both (Scale.R g) _ q187 q188 q164 q166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q321 q322 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q324 := @Cash.Proof.both (Scale.R g) _ q190 q191 q175 q176 Cash.Proof.z Cash.Proof.z Cash.Proof.z q320 q323 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q325 := @Cash.Proof.cLeaf (Scale.R g) q8 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q326 := @Cash.Proof.both (Scale.R g) _ q194 q35 q172 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q325 q43 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q327 := @Cash.Proof.both (Scale.R g) _ q196 q197 q177 q174 Cash.Proof.z Cash.Proof.z Cash.Proof.z q324 q326 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q331 := fun (q58 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q60 (Cash.Proof.node q22 q61))) => have q139 := (fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.eq q77) =>
                  have q84 := (Cash.Proof.hadd _ _ _ _ _ q83 q76 (@Cash.Proof.left1 _ _ q29 _ q77 q66 _ (@Cash.Proof.right1 _ _ q66 q67 _ _ q66 q64 (@Cash.Proof.azr _ _ q66)) (@Cash.Proof.aj _ _ q29 q66)) :); have q98 := (fun
                  (q78 : Cash.Proof.Holds Cash.Proof.Kind.ge q81) => have q89 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q78 q84 q86) q88 :); have q92 := (@Cash.Proof.heqMul (Scale.R g) _ q81 q23 q60
                  (Cash.Proof.heq _ _ q78 q84 q86) q91 :); have q96 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q92 q95) q58 (@Cash.Proof.right0 _ _ q60 _ _ _ _ (@Cash.Proof.both _ _ _ q35 q20 q59 _ _ _
                  (@Cash.Proof.cLeaf _ _ q19 _ _ rfl) q43 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl _ _ _)) :); have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 q96 (@Cash.Proof.both _ _ _ _ q22 q61 _ _ _
                  (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) q45 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q97 :) :); have q137 := (fun (q99 : Cash.Proof.Holds Cash.Proof.Kind.gt q100) =>
                  have q124 := (Cash.Proof.hadd _ _ _ _ _ q99 (Cash.Proof.heqMul _ _ _ q76 q121) q123 :); have q128 := (fun (q113 : Cash.Proof.Holds Cash.Proof.Kind.eq q115) => have q127 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                  (Cash.Proof.heqMul _ _ _ q113 q118) q124 q126 :); (Cash.Proof.hfalse q127 :) :); have q129 := (Or.resolve_left (Or.imp q108 q111 (And.right q112)) q128 :); have q133 := (Cash.Proof.hadd _ _ _ _ _ q99
                  (Cash.Proof.heqMul _ _ _ q129 q132) (@Cash.Proof.right1 _ _ q131 q79 q100 q66 _ (@Cash.Proof.left0 _ _ q29 q66 q79 _ q66 (@Cash.Proof.cLeaf _ _ q26 _ _ rfl) (@Cash.Proof.azl _ _ q66)) (@Cash.Proof.aj _ _ q131 q66)) :);
                  have q136 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 q133 q135 :); (Cash.Proof.hfalse q136 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.both _ _ _ _ q29 q66 _ _ _ q27
                  (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))) q98 q137 :) :); have q329 := (fun (q140 : Cash.Proof.Holds Cash.Proof.Kind.eq q67) =>
                  have q144 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (@Cash.Proof.hadd _ _ _ _ _ q115 _ (@Cash.Proof.hpos _ _ _ rfl) q83 (@Cash.Proof.aj _ _ _ q115)) q140 (Cash.Proof.left1 _ _ _ _ _ q143 q30) :); have q148 := (fun
                  (q141 : Cash.Proof.Holds Cash.Proof.Kind.eq q142) => have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q142 q131 _ q141 q132) q144 q146 :); (Cash.Proof.hfalse q147 :) :);
                  have q149 := (Or.resolve_right (Or.imp q108 q111 (And.right q112)) q148 :); have q179 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q149 q118) q178 :); have q202 := (Cash.Proof.hadd _ _ _ _ _ q201 q140
                  (@Cash.Proof.aj (Scale.R g) q8 q66 q67) :); have q224 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q202 q204 q205) (Cash.Proof.mulR _ _ _ _ _ _ q220 q218 q223) :); have q237 := (Cash.Proof.heqMul _ _ _
                  (Cash.Proof.heqMul _ _ _ q140 q120) (Cash.Proof.mulR _ _ _ _ _ _ q235 q230 q236) :); have q294 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q224 q237 q252)
                  (Cash.Proof.hmul _ _ _ _ _ q58 q204 q277) q293 :); have q300 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q149 q118) q299 :); have q301 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q202 q204 q205)
                  (@Cash.Proof.mulL _ _ q66 q67 _ q22 q298 _ q17 q296 (@Cash.Proof.aj _ _ q22 q298)) :); have q311 := (Cash.Proof.hadd _ _ _ _ _ q58 (Cash.Proof.heqMul _ _ _ q301 q306) q310 :);
                  have q312 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q300 q311 (@Cash.Proof.right1 _ _ q60 q308 _ _ q60 (@Cash.Proof.both _ _ q298 q297 q305 q61 _ _ _ (@Cash.Proof.cLeaf _ _ q227 _ _ (@Eq.refl Bool true)) q45
                  (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ q60)) :); have q317 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q294 q312 q316 :);
                  have q328 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q179 q198) q317 q327 :); (Cash.Proof.hfalse q328 :) :); (Or.elim (Or.imp q70 q74 (And.right q75)) q139 q329 :)
                let q333 := Cash.Proof.node q221 q35
                have q337 := Cash.Proof.right1 _ _ _ _ _ q64 (@Cash.Proof.azr (Scale.R g) q8 q66)
                have q338 := Cash.Proof.left1 _ _ _ _ _ q337 (@Cash.Proof.aj (Scale.R g) q8 q29 q66)
                have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q21) rfl
                have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q44) rfl
                have q342 := Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@Cash.Proof.aj (Scale.R g) q8 q22 q61)
                have q345 := @Cash.Proof.cLeaf (Scale.R g) q8 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q346 := Cash.Proof.both _ _ _ _ _ _ _ q51 q345 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q351 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q26) rfl
                have q352 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q63) rfl
                have q353 := Cash.Proof.mulL _ _ _ _ _ _ q351 q352 (@Cash.Proof.aj (Scale.R g) q8 q29 q114)
                have q354 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 rfl
                have q355 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q8 q11)
                have q356 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q355 rfl
                let q357 := Cash.Proof.pre q3 1 q11
                let q358 := Cash.Proof.leaf ⟨1, 0, 0⟩ q357
                let q359 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
                have q360 := Cash.Proof.mulL _ _ _ _ _ _ q356 q354 (@Cash.Proof.ajs (Scale.R g) q8 q358 q359)
                have q361 := @Cash.Proof.ajs (Scale.R g) q8 q115 (Cash.Proof.node q359 q358)
                have q362 := Cash.Proof.hmul _ _ _ _ _ q83 q105 (Cash.Proof.mulR _ _ _ _ _ _ q353 q360 q361)
                have q363 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q355 rfl
                have q364 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q8 Cash.Proof.eps)
                have q365 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q364 rfl
                let q366 := Cash.Proof.pre q3 2 Cash.Proof.eps
                let q367 := Cash.Proof.leaf ⟨1, 0, 0⟩ q366
                let q368 := Cash.Proof.leaf ⟨0, 1, 0⟩ q357
                have q369 := Cash.Proof.mulR _ _ _ _ _ _ q365 q363 (@Cash.Proof.aj (Scale.R g) q8 q367 q368)
                have q370 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q8 q11)
                have q371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q370 rfl
                have q372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 rfl
                let q373 := Cash.Proof.leaf ⟨1, 0, 0⟩ q211
                have q374 := @Cash.Proof.mulR (Scale.R g) _ q29 q66 q66 q368 q373 (Cash.Proof.node q373 q368) q371 q372 (@Cash.Proof.ajs (Scale.R g) q8 q368 q373)
                have q375 := @Cash.Proof.aLeaf (Scale.R g) q8 q357 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                have q376 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.node q367 q373) (Cash.Proof.leaf ⟨0, 2, 0⟩ q357)
                have q377 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q367 q373) q375 q376
                have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q364 rfl
                have q380 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
                let q381 := Cash.Proof.leaf ⟨0, 1, 0⟩ q366
                have q382 := Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@Cash.Proof.aj (Scale.R g) q8 q381 q358)
                have q383 := @Cash.Proof.cLeaf (Scale.R g) q8 q366 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q384 := @Cash.Proof.left0 (Scale.R g) _ q367 q373 q381 Cash.Proof.z q373 q383 (@Cash.Proof.azl (Scale.R g) q8 q373)
                have q385 := @Cash.Proof.aLeaf (Scale.R g) q8 q357 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q386 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q367 q373) (Cash.Proof.leaf ⟨0, 2, 0⟩ q357) q381 q358 q373 q368 (Cash.Proof.node q373 q368) q384 q385 (@Cash.Proof.aj (Scale.R g) q8 q373 q368)
                have q389 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q206 rfl
                have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
                let q391 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                have q392 := @Cash.Proof.ajs (Scale.R g) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q211) q391
                have q393 := Cash.Proof.hmul _ _ _ _ _ q204 q201 (Cash.Proof.mulL _ _ _ _ _ _ q389 q390 q392)
                have q394 := @Cash.Proof.cLeaf (Scale.R g) q8 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q395 := @Cash.Proof.cLeaf (Scale.R g) q8 q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q396 := @Cash.Proof.both (Scale.R g) _ q359 q373 q391 (Cash.Proof.leaf ⟨0, 1, 0⟩ q211) Cash.Proof.z Cash.Proof.z Cash.Proof.z q394 q395 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q397 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.node q359 q373) q115 (Cash.Proof.node q391 (Cash.Proof.leaf ⟨0, 1, 0⟩ q211)) Cash.Proof.z q115 q396 (@Cash.Proof.azl (Scale.R g) q8 q115)
                have q414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q169) rfl
                have q415 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q8 q9)
                have q416 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q415 rfl
                let q417 := Cash.Proof.pre q3 2 q9
                let q418 := Cash.Proof.leaf ⟨0, 1, 0⟩ q417
                have q419 := Cash.Proof.mulL _ _ _ _ _ _ q416 q414 (@Cash.Proof.aj (Scale.R g) q8 q418 q261)
                have q420 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q295) rfl
                have q421 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q3 _ _ _ 1 1 q38) rfl
                let q422 := Cash.Proof.pre q3 2 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                let q423 := Cash.Proof.leaf ⟨1, 0, 0⟩ q422
                have q424 := Cash.Proof.mulL _ _ _ _ _ _ q421 q420 (@Cash.Proof.ajs (Scale.R g) q8 q423 q268)
                let q425 := Cash.Proof.node q418 q261
                let q426 := Cash.Proof.node q268 q423
                have q427 := Cash.Proof.mulR _ _ _ _ _ _ q419 q424 (@Cash.Proof.aj (Scale.R g) q8 q425 q426)
                have q428 := Cash.Proof.mulR _ _ _ _ _ _ q173 q427 (@Cash.Proof.ajs _ _ q174 _)
                have q430 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q150 rfl
                have q431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q415 rfl
                let q432 := Cash.Proof.leaf ⟨1, 0, 0⟩ q417
                have q433 := Cash.Proof.mulR _ _ _ _ _ _ q430 q431 (@Cash.Proof.ajs (Scale.R g) q8 q154 q432)
                have q434 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q159 rfl
                have q435 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q3 _ _ _ 1 1 q38) rfl
                let q436 := Cash.Proof.leaf ⟨0, 1, 0⟩ q422
                have q437 := Cash.Proof.mulR _ _ _ _ _ _ q434 q435 (@Cash.Proof.aj (Scale.R g) q8 q164 q436)
                have q438 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.node q432 q154) (Cash.Proof.node q164 q436)
                have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q206) rfl
                have q441 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q254) rfl
                have q442 := @Cash.Proof.mulR (Scale.R g) _ q80 q114 q221 q213 q157 q214 q440 q441 (@Cash.Proof.aj (Scale.R g) q8 q213 q157)
                have q443 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q257) rfl
                have q444 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q259) rfl
                let q445 := Cash.Proof.node q234 q183
                have q446 := @Cash.Proof.mulR (Scale.R g) _ q80 q114 q35 q183 q234 q445 q443 q444 (@Cash.Proof.ajs (Scale.R g) q8 q183 q234)
                have q447 := Cash.Proof.mulL _ _ _ _ _ _ q442 q446 (@Cash.Proof.aj (Scale.R g) q8 q214 q445)
                have q448 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi2 _ _ _ 1 q206) rfl
                have q449 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qi2 _ _ _ 1 q254) rfl
                have q450 := @Cash.Proof.mulR (Scale.R g) _ q80 q114 q304 q216 q166 q217 q448 q449 (@Cash.Proof.ajs (Scale.R g) q8 q216 q166)
                have q451 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q264) rfl
                have q452 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q266) rfl
                let q453 := Cash.Proof.node q187 q229
                have q454 := @Cash.Proof.mulR (Scale.R g) _ q80 q114 q297 q187 q229 q453 q451 q452 (@Cash.Proof.aj (Scale.R g) q8 q187 q229)
                have q455 := Cash.Proof.mulL _ _ _ _ _ _ q450 q454 (@Cash.Proof.ajs (Scale.R g) q8 q217 q453)
                let q456 := Cash.Proof.node q214 q445
                let q457 := Cash.Proof.node q453 q217
                have q458 := Cash.Proof.mulL _ _ _ _ _ _ q447 q455 (@Cash.Proof.aj (Scale.R g) q8 q456 q457)
                have q459 := @Cash.Proof.cLeaf (Scale.R g) q8 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q460 := @Cash.Proof.right1 (Scale.R g) _ q234 q183 q154 Cash.Proof.z q234 q459 (@Cash.Proof.azr (Scale.R g) q8 q234)
                let q461 := Cash.Proof.node q214 q432
                have q462 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q8 q432 q214) q460 (@Cash.Proof.aj (Scale.R g) q8 q461 q234)
                have q463 := @Cash.Proof.cLeaf (Scale.R g) q8 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q464 := @Cash.Proof.right0 (Scale.R g) _ q187 q229 q164 Cash.Proof.z q229 q463 (@Cash.Proof.azl (Scale.R g) q8 q229)
                let q465 := Cash.Proof.node q217 q436
                have q466 := Cash.Proof.both _ _ _ _ _ _ _ q464 (@Cash.Proof.ajs (Scale.R g) q8 q436 q217) (@Cash.Proof.aj (Scale.R g) q8 q229 q465)
                have q467 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.node q461 q234) (Cash.Proof.node q229 q465)
                have q470 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q212) rfl
                have q471 := Cash.Proof.mulL _ _ _ _ _ _ q470 q180 (@Cash.Proof.aj (Scale.R g) q8 q288 q182)
                have q472 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q215) rfl
                have q473 := Cash.Proof.mulL _ _ _ _ _ _ q186 q472 (@Cash.Proof.aj (Scale.R g) q8 q188 q272)
                let q474 := Cash.Proof.node q292 q274
                have q475 := @Cash.Proof.mulL (Scale.R g) _ q214 q217 q131 q292 q274 q474 q471 q473 (@Cash.Proof.aj (Scale.R g) q8 q292 q274)
                have q476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q19) rfl
                have q477 := Cash.Proof.mulL _ _ _ _ _ _ q193 q476 (@Cash.Proof.aj (Scale.R g) q8 q194 q20)
                let q478 := Cash.Proof.node q194 q20
                have q479 := Cash.Proof.mulL _ _ _ _ _ _ q475 q477 (@Cash.Proof.aj (Scale.R g) q8 q474 q478)
                have q481 := @Cash.Proof.cLeaf (Scale.R g) q8 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q482 := @Cash.Proof.right0 (Scale.R g) _ q22 q298 q304 Cash.Proof.z q298 q481 (@Cash.Proof.azl (Scale.R g) q8 q298)
                let q483 := Cash.Proof.node q298 q297
                have q484 := @Cash.Proof.left0 (Scale.R g) _ q304 q297 (Cash.Proof.node q22 q298) q298 q483 q482 (@Cash.Proof.aj (Scale.R g) q8 q298 q297)
                have q485 := Cash.Proof.left1 _ _ _ _ _ q484 (@Cash.Proof.aj (Scale.R g) q8 q333 q483)
                have q487 := Cash.Proof.left1 _ _ _ _ _ q51 (@Cash.Proof.azr (Scale.R g) q8 q194)
                have q488 := Cash.Proof.right0 _ _ _ _ _ q487 (@Cash.Proof.aj (Scale.R g) q8 q194 q35)
                have q489 := @Cash.Proof.right0 (Scale.R g) _ q333 q483 q478 q197 (Cash.Proof.node q197 q483) q488 (@Cash.Proof.aj (Scale.R g) q8 q197 q483)
                have q490 := @Cash.Proof.aj (Scale.R g) q8 q474 (Cash.Proof.node q197 q483)
                have q492 := @Cash.Proof.cLeaf (Scale.R g) q8 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q493 := @Cash.Proof.both (Scale.R g) _ q213 q157 q288 q182 Cash.Proof.z Cash.Proof.z Cash.Proof.z q286 q492 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q494 := @Cash.Proof.left0 (Scale.R g) _ q214 q432 q292 Cash.Proof.z q432 q493 (@Cash.Proof.azl (Scale.R g) q8 q432)
                let q495 := Cash.Proof.node q432 q234
                have q496 := @Cash.Proof.left0 (Scale.R g) _ q461 q234 q292 q432 q495 q494 (@Cash.Proof.aj (Scale.R g) q8 q432 q234)
                have q497 := @Cash.Proof.cLeaf (Scale.R g) q8 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q498 := @Cash.Proof.both (Scale.R g) _ q166 q216 q188 q272 Cash.Proof.z Cash.Proof.z Cash.Proof.z q497 q281 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q499 := @Cash.Proof.left0 (Scale.R g) _ q217 q436 q274 Cash.Proof.z q436 q498 (@Cash.Proof.azl (Scale.R g) q8 q436)
                let q500 := Cash.Proof.node q229 q436
                have q501 := @Cash.Proof.left1 (Scale.R g) _ q229 q465 q274 q436 q500 q499 (@Cash.Proof.aj (Scale.R g) q8 q229 q436)
                have q502 := Cash.Proof.both _ _ _ _ _ _ _ q496 q501 (@Cash.Proof.aj (Scale.R g) q8 q495 q500)
                have q503 := @Cash.Proof.cLeaf (Scale.R g) q8 q227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q504 := @Cash.Proof.cLeaf (Scale.R g) q8 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q505 := @Cash.Proof.both (Scale.R g) _ q305 q61 q298 q297 Cash.Proof.z Cash.Proof.z Cash.Proof.z q503 q504 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q506 := @Cash.Proof.right1 (Scale.R g) _ q197 q483 q308 Cash.Proof.z q197 q505 (@Cash.Proof.azr (Scale.R g) q8 q197)
                have q507 := @Cash.Proof.aj (Scale.R g) q8 (Cash.Proof.node q495 q500) q197
                have q509 := @Cash.Proof.cLeaf (Scale.R g) q8 q417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q510 := @Cash.Proof.cLeaf (Scale.R g) q8 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q511 := @Cash.Proof.both (Scale.R g) _ q418 q261 q432 q234 Cash.Proof.z Cash.Proof.z Cash.Proof.z q509 q510 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q512 := @Cash.Proof.cLeaf (Scale.R g) q8 q228 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q513 := @Cash.Proof.cLeaf (Scale.R g) q8 q422 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q514 := @Cash.Proof.both (Scale.R g) _ q268 q423 q229 q436 Cash.Proof.z Cash.Proof.z Cash.Proof.z q512 q513 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q515 := @Cash.Proof.both (Scale.R g) _ q425 q426 q495 q500 Cash.Proof.z Cash.Proof.z Cash.Proof.z q511 q514 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q516 := @Cash.Proof.cLeaf (Scale.R g) q8 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q517 := @Cash.Proof.both (Scale.R g) _ q172 q59 q194 q35 Cash.Proof.z Cash.Proof.z Cash.Proof.z q516 q345 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q518 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q425 q426) q174 (Cash.Proof.node q495 q500) q197 Cash.Proof.z Cash.Proof.z Cash.Proof.z q515 q517 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q233) (@Eq.refl Bool true)
                let q531 := Cash.Proof.node q182 q261
                have q532 := @Cash.Proof.mulL (Scale.R g) _ q157 q234 q131 q182 q261 q531 q180 q530 (@Cash.Proof.aj (Scale.R g) q8 q182 q261)
                have q533 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q8 q228) (@Eq.refl Bool true)
                let q534 := Cash.Proof.node q268 q188
                have q535 := @Cash.Proof.mulL (Scale.R g) _ q229 q166 q131 q268 q188 q534 q533 q186 (@Cash.Proof.aj (Scale.R g) q8 q268 q188)
                have q536 := Cash.Proof.mulL _ _ _ _ _ _ q532 q535 (@Cash.Proof.aj (Scale.R g) q8 q531 q534)
                have q538 := @Cash.Proof.aLeaf (Scale.R g) q8 q156 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                let q539 := Cash.Proof.leaf ⟨0, 2, 0⟩ q156
                have q540 := Cash.Proof.left1 _ _ _ _ _ q538 (@Cash.Proof.aj (Scale.R g) q8 q288 q539)
                let q541 := Cash.Proof.node q288 q539
                have q542 := Cash.Proof.right0 _ _ _ _ _ q540 (@Cash.Proof.aj (Scale.R g) q8 q541 q261)
                have q543 := @Cash.Proof.aLeaf (Scale.R g) q8 q165 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                let q544 := Cash.Proof.leaf ⟨2, 0, 0⟩ q165
                have q545 := Cash.Proof.left0 _ _ _ _ _ q543 (@Cash.Proof.aj (Scale.R g) q8 q544 q272)
                let q546 := Cash.Proof.node q544 q272
                have q547 := Cash.Proof.right1 _ _ _ _ _ q545 (@Cash.Proof.aj (Scale.R g) q8 q268 q546)
                let q548 := Cash.Proof.node q541 q261
                let q549 := Cash.Proof.node q268 q546
                have q550 := Cash.Proof.both _ _ _ _ _ _ _ q542 q547 (@Cash.Proof.aj (Scale.R g) q8 q548 q549)
                let q551 := Cash.Proof.node q548 q549
                have q552 := Cash.Proof.left0 _ _ _ _ _ q550 (@Cash.Proof.aj (Scale.R g) q8 q551 q478)
                have q553 := @Cash.Proof.cLeaf (Scale.R g) q8 q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q554 := @Cash.Proof.aLeaf (Scale.R g) q8 q156 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q555 := @Cash.Proof.both (Scale.R g) _ q288 q539 q213 q157 Cash.Proof.z q182 q182 q553 q554 (@Cash.Proof.azl (Scale.R g) q8 q182)
                have q556 := @Cash.Proof.right0 (Scale.R g) _ q234 q183 q261 Cash.Proof.z q183 q510 (@Cash.Proof.azl (Scale.R g) q8 q183)
                have q557 := @Cash.Proof.both (Scale.R g) _ q541 q261 q214 q445 q182 q183 q190 q555 q556 (@Cash.Proof.aj (Scale.R g) q8 q182 q183)
                have q558 := @Cash.Proof.right1 (Scale.R g) _ q187 q229 q268 Cash.Proof.z q187 q512 (@Cash.Proof.azr (Scale.R g) q8 q187)
                have q559 := @Cash.Proof.aLeaf (Scale.R g) q8 q165 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q560 := @Cash.Proof.cLeaf (Scale.R g) q8 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q561 := @Cash.Proof.both (Scale.R g) _ q544 q272 q166 q216 q188 Cash.Proof.z q188 q559 q560 (@Cash.Proof.azr (Scale.R g) q8 q188)
                have q562 := @Cash.Proof.both (Scale.R g) _ q268 q546 q453 q217 q187 q188 q191 q558 q561 (@Cash.Proof.aj (Scale.R g) q8 q187 q188)
                have q563 := @Cash.Proof.both (Scale.R g) _ q548 q549 q456 q457 q190 q191 q196 q557 q562 (@Cash.Proof.aj (Scale.R g) q8 q190 q191)
                have q564 := @Cash.Proof.left0 (Scale.R g) _ q551 q478 (Cash.Proof.node q456 q457) q196 (Cash.Proof.node q196 q478) q563 (@Cash.Proof.aj (Scale.R g) q8 q196 q478)
                have q566 := Cash.Proof.mulL _ _ _ _ _ _ q303 q341 (@Cash.Proof.aj (Scale.R g) q8 q305 q61)
                have q569 := Cash.Proof.right1 _ _ _ _ _ q505 (@Cash.Proof.azr (Scale.R g) q8 q333)
                have q572 := Cash.Proof.both _ _ _ _ _ _ _ q492 q459 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q573 := Cash.Proof.both _ _ _ _ _ _ _ q463 q497 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q574 := Cash.Proof.both _ _ _ _ _ _ _ q572 q573 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q575 := Cash.Proof.both _ _ _ _ _ _ _ q574 q517 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q579 := fun (q332 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q333 (Cash.Proof.node q304 q297))) => have q522 := (fun (q334 : Cash.Proof.Holds Cash.Proof.Kind.eq q77) => have q348 := (fun
                  (q336 : Cash.Proof.Holds Cash.Proof.Kind.ge q81) => have q339 := (Cash.Proof.heq _ _ q336 (Cash.Proof.hadd _ _ _ _ _ q83 q334 q338) q86 :); have q343 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q339 q88) q342 :);
                  have q344 := (Cash.Proof.hadd _ _ _ _ _ q332 q343 (@Cash.Proof.left1 _ _ q333 _ _ _ q333 (@Cash.Proof.both _ _ q304 q297 q22 q61 _ _ _ (@Cash.Proof.cLeaf _ _ q21 _ _ (@Eq.refl Bool true)) q45 (@Cash.Proof.azl
                  (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ q333)) :); have q347 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q339 q91) q344 q346 :); (Cash.Proof.hfalse q347 :) :); have q407 := (fun
                  (q335 : Cash.Proof.Holds Cash.Proof.Kind.gt q79) => have q405 := (fun (q349 : Cash.Proof.Holds Cash.Proof.Kind.gt q100) => have q378 := (Cash.Proof.hmul _ _ _ _ _ q349 q349 (Cash.Proof.mulL _ _ _ _ _ _ q369 q374 q377) :);
                  have q387 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q378 (Cash.Proof.hmul _ _ _ _ _ q349 q335 q382) q386 :); have q388 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q362 q387
                  (@Cash.Proof.left0 _ _ _ q115 _ _ _ (@Cash.Proof.both _ _ q359 q358 q373 q368 _ _ _ (@Cash.Proof.aj _ _ q359 q373) (@Cash.Proof.cLeaf _ _ q357 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _))
                  (@Cash.Proof.aj _ _ _ q115)) :); have q398 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q388 q393 q397 :); have q400 := (fun (q350 : Cash.Proof.Holds Cash.Proof.Kind.eq q115) =>
                  have q399 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q115 q131 _ q350 q118) q398 q126 :); (Cash.Proof.hfalse q399 :) :); have q401 := (Or.resolve_left (Or.imp q108 q111
                  (And.right q112)) q400 :); have q402 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q105 q388 (@Cash.Proof.both _ _ _ q80 _ q115 _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.right1 _ _ q29 q114 q80 _ _ (@Cash.Proof.aj
                  (Scale.R g) q8 q80 q114) (@Cash.Proof.aj _ _ q29 _)) (@Cash.Proof.aj _ _ _ _)) :); have q403 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q402 (@Cash.Proof.hadd _ _ _ _ _ q77 _ q393 q334
                  (@Cash.Proof.aj _ _ _ q77)) (@Cash.Proof.both _ _ _ _ _ q77 _ q29 q142 (@Cash.Proof.left1 _ _ _ _ _ _ _ q396 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.left1 _ _ q29 _ q77 _ q29
                  (@Cash.Proof.both _ _ q80 q114 q66 q67 _ _ _ q85 q64 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azr (Scale.R g) q8 q29)) q30) :); have q404 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                  (Cash.Proof.heqMul _ _ _ q401 q132) q403 q146 :); (Cash.Proof.hfalse q404 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q86) q348 q405 :) :); have q480 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q77 _ _ q334
                  (Cash.Proof.mulR _ _ _ _ _ _ q220 q218 q223)) q479 :); have q486 := (Cash.Proof.hadd _ _ _ _ _ q332 (@Cash.Proof.heqMul _ _ q77 _ _ q334 (@Cash.Proof.mulL _ _ q66 q67 _ q22 q298 _ q17 q296
                  (@Cash.Proof.aj _ _ q22 q298))) q485 :); have q491 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q480 q486 (Cash.Proof.left1 _ _ _ _ _ q489 q490) :); have q520 := (fun (q408 : Cash.Proof.Holds Cash.Proof.Kind.ge q29) =>
                  have q410 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos (Scale.R g) q8 (⟨1, 0, 0⟩) rfl) q408 q30 :); have q412 := (fun (q409 : Cash.Proof.Holds Cash.Proof.Kind.eq q142) =>
                  have q411 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q142 q131 _ q409 q132) q410 q146 :); (Cash.Proof.hfalse q411 :) :); have q413 := (Or.resolve_right (Or.imp q108 q111
                  (And.right q112)) q412 :); have q429 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q413 q118) q428 :); have q439 := (Cash.Proof.hmul _ _ _ _ _ q408 q332 (Cash.Proof.mulR _ _ _ _ _ _ q433 q437 q438) :);
                  have q468 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q439 (Cash.Proof.hmul _ _ _ _ _ q332 q204 q458) (Cash.Proof.both _ _ _ _ _ _ _ q462 q466 q467) :);
                  have q469 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.heqMul _ _ _ q131 q308 (@Cash.Proof.heqMul _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q413 q118) q299)
                  (@Cash.Proof.mulL _ _ q298 q297 q131 q305 q61 q308 q303 q341 (@Cash.Proof.aj (Scale.R g) q8 q305 q61))) q468 (@Cash.Proof.ajs _ _ q308 _) :);
                  have q508 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q469 q491 (Cash.Proof.both _ _ _ _ _ _ _ q502 q506 q507) :); have q519 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q429 q508 q518 :);
                  (Cash.Proof.hfalse q519 :) :); (Or.elim (Cash.Proof.branchStrong _ _ q27) q407 q520 :) :); have q577 := (fun (q523 : Cash.Proof.Holds Cash.Proof.Kind.eq q67) => have q526 := (fun
                  (q524 : Cash.Proof.Holds Cash.Proof.Kind.eq q142) => have q525 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q142 q131 _ q524 q132) (@Cash.Proof.hadd _ _ _ _ _ q67 q142
                  (@Cash.Proof.hadd _ _ _ _ _ q115 _ (@Cash.Proof.hpos (Scale.R g) q8 (⟨1, 0, 0⟩) rfl) q83 (@Cash.Proof.aj _ _ _ q115)) q523 (Cash.Proof.left1 _ _ _ _ _ q143 q30)) q146 :); (Cash.Proof.hfalse q525 :) :);
                  have q527 := (Or.resolve_right (Or.imp q108 q111 (And.right q112)) q526 :); have q528 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q527 q118) q178 :); have q529 := (Cash.Proof.heqMul _ _ _
                  (@Cash.Proof.heqMul _ _ q77 _ _ (@Cash.Proof.heq _ _ q77 _ (@Cash.Proof.hadd _ _ _ _ q66 q67 q77 q201 q523 (@Cash.Proof.aj (Scale.R g) q8 q66 q67)) q204 q205) (Cash.Proof.mulR _ _ _ _ _ _ q220 q218 q223)) q479 :);
                  have q537 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q114 _ _ (@Cash.Proof.heqMul _ _ q67 q131 q114 q523 q120) (Cash.Proof.mulR _ _ _ _ _ _ q235 q230 q236)) q536 :);
                  have q565 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q529 q537 q552) (Cash.Proof.hmul _ _ _ _ _ q332 q204 q458) q564 :); have q567 := (Cash.Proof.heqMul _ _ _
                  (@Cash.Proof.heqMul _ _ _ _ q483 (Cash.Proof.heqMul _ _ _ q527 q118) q299) q566 :); have q568 := (Cash.Proof.hadd _ _ _ _ _ q332 (@Cash.Proof.heqMul _ _ q77 _ _ (@Cash.Proof.heq _ _ q77 _
                  (@Cash.Proof.hadd _ _ _ _ q66 q67 q77 q201 q523 (@Cash.Proof.aj (Scale.R g) q8 q66 q67)) q204 q205) (@Cash.Proof.mulL _ _ q66 q67 _ q22 q298 _ q17 q296 (@Cash.Proof.aj _ _ q22 q298))) q485 :);
                  have q570 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q567 q568 q569 :); have q571 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q565 q570 (@Cash.Proof.left1 _ _ q196 q478 q333 q197 _ q488
                  (@Cash.Proof.aj (Scale.R g) q8 q196 q197)) :); have q576 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q528 q571 q575 :); (Cash.Proof.hfalse q576 :) :); (Or.elim (Or.imp q70 q74 (And.right q75)) q522 q577 :)
                have q581 := fun (q1 : ¬q4 = q5) => Or.elim (Or.imp q49 q57 (Cash.Proof.neCases _ _ _ q1)) q331 q579
                exact Classical.byContradiction q581)
theorem tr_inf_add_tr_sup : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by (suffices q0 : ∀ (x y : Scale.R g), min x y + max x y = x + y from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                            have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                            have q3 := Joint.stat_add _ (Joint.stat_tr _ (Joint.rep_inf _ q1 q2)) (Joint.stat_tr _ (Joint.rep_sup _ q1 q2))
                                                                            have q4 := Joint.stat_add _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
                                                                            have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                            exact Joint.stat_eq _ q3 q4 (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
                                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1 qi2
                                                                                   let q2 := min qi1 qi2 + max qi1 qi2
                                                                                   have q4 := @Scale.instIsStrictOrderedRingR g
                                                                                   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                                                   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                   let q7 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                                                   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                   have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (@Cash.Proof.aj
                                                                                     (Scale.R g) q5 q6 q8)
                                                                                   let q10 := Cash.Proof.pre (max qi1 qi2) 1 Cash.Proof.eps
                                                                                   have q11 := @Cash.Proof.cLeaf (Scale.R g) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   let q12 := Cash.Proof.pre (min qi1 qi2) 1 Cash.Proof.eps
                                                                                   have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q14 := Cash.Proof.both _ _ _ _ _ _ _ q11 q13 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)
                                                                                     (@Cash.Proof.ajs _ _ _ _)) q14
                                                                                   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                                   have q17 := @Cash.Proof.ajs (Scale.R g) q5 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                                                   have q18 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q6 q16) q17 (@Cash.Proof.aj _ _ _ _)
                                                                                   have q20 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (qi1 + qi2)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ q5 _ _ _ _ _ q9 q15 q18) q3
                                                                                   have q22 := @Cash.Proof.normAtom (Scale.R g) q5 (min qi1 qi2)
                                                                                   have q23 := @Cash.Proof.normAtom (Scale.R g) q5 (max qi1 qi2)
                                                                                   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                                   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                                   have q26 := Cash.Proof.normAdd _ _ _ _ _ q22 q23 (@Cash.Proof.ajs (Scale.R g) q5 q24 q25)
                                                                                   have q27 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q28 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                   have q31 := @Cash.Proof.aj (Scale.R g) q5 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                                                   have q32 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q25 q30) q31 (@Cash.Proof.aj _ _ _ _)
                                                                                   have q33 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q9 q29) q32
                                                                                   have q34 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 + qi2) q2) => Cash.Proof.certify _ _ _ _ q33 q21
                                                                                   let q36 := Cash.Proof.node q6 q16
                                                                                   let q37 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q8
                                                                                   have q38 := And.right (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                                   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi2 q25 _ _ q23 (@Cash.Proof.normNeg _ _ qi2 q8 _ (@Cash.Proof.normAtom
                                                                                     (Scale.R g) q5 qi2) q28) (@Cash.Proof.aj _ _ q25 _)) (And.left q38)
                                                                                   have q42 := fun (q40 : min qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 _ q6 _ _ (@Cash.Proof.normAtom
                                                                                     (Scale.R g) q5 qi1) (@Cash.Proof.normNeg _ _ _ q24 _ q22 q13) (@Cash.Proof.aj _ _ q6 _)) q40
                                                                                   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (Cash.Proof.normNeg _ _ _ q22 q13) q17
                                                                                   have q46 := fun (q43 : min qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q44 q43
                                                                                   have q47 := And.right (@Cash.Rules.min_rule (Scale.R g) q5 qi1 qi2)
                                                                                   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q12) rfl
                                                                                   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q7) rfl
                                                                                   have q52 := And.left (@Cash.Rules.max_rule (Scale.R g) q5 qi1 qi2)
                                                                                   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 q25 q30 _ q23 (@Cash.Proof.normNeg _ _ qi1 q6 q30
                                                                                     (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q27) (@Cash.Proof.ajs (Scale.R g) q5 q25 q30)) q52
                                                                                   have q55 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q13 q55 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   have q60 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
                                                                                   have q62 := Cash.Proof.mulL _ _ _ _ _ _ q61 q49 (@Cash.Proof.aj (Scale.R g) q5 q30 q24)
                                                                                   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q11 q55 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   have q66 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q36 q37)) => have q54 := (Cash.Proof.hadd _ _ _ _ _ q35 q53
                                                                                     (@Cash.Proof.left0 _ _ q36 q37 _ _ q37 (@Cash.Proof.both _ _ q6 q16 q30 q25 _ _ _ q27 (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl
                                                                                     (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azl _ _ q37)) :); have q58 := (fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) =>
                                                                                     have q51 := (Cash.Proof.heqMul _ _ _ q48 (Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q31) :);
                                                                                     have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q51 q54 q56 :); (Cash.Proof.hfalse q57 :) :); have q59 := (Or.resolve_right (Or.imp q42 q46
                                                                                     (And.right q47)) q58 :); have q63 := (Cash.Proof.hadd _ _ _ _ _ q35 (Cash.Proof.heqMul _ _ _ q59 q62) (@Cash.Proof.both _ _ q36 q37 q30 q24 q16 q8 _
                                                                                     (@Cash.Proof.left0 _ _ q6 q16 q30 _ q16 q27 (@Cash.Proof.azl _ _ q16)) (@Cash.Proof.left0 _ _ _ q8 q24 _ q8 (@Cash.Proof.cLeaf _ _ q12 _ _ rfl)
                                                                                     (@Cash.Proof.azl _ _ q8)) (@Cash.Proof.aj _ _ q16 q8)) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q63 q64 :);
                                                                                     (Cash.Proof.hfalse q65 :)
                                                                                   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (Cash.Proof.normNeg _ _ _ q23 q11) (@Cash.Proof.aj (Scale.R g) q5 q6 q16)
                                                                                   have q71 := fun (q68 : max qi1 qi2 = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q69 q68
                                                                                   have q74 := fun (q72 : max qi1 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 _ q8 q16 _ (@Cash.Proof.normAtom
                                                                                     (Scale.R g) q5 qi2) (Cash.Proof.normNeg _ _ _ q23 q11) (@Cash.Proof.ajs _ _ q8 q16)) q72
                                                                                   have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 (And.left q47)
                                                                                   have q78 := @Cash.Proof.cLeaf (Scale.R g) q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                   have q79 := Cash.Proof.both _ _ _ _ _ _ _ q78 q28 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   have q83 := And.left (@Cash.Rules.min_rule (Scale.R g) q5 qi1 qi2)
                                                                                   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ qi1 _ q6 _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1)
                                                                                     (Cash.Proof.normNeg _ _ _ q22 q13) (@Cash.Proof.aj _ _ q6 _)) q83
                                                                                   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q27 q78 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                                                   have q89 := fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node q30 q25) (Cash.Proof.node q24 (Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q7)))) => have q81 := (fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.eq q36) => have q77 := (Cash.Proof.hadd _ _ _ _ _ q67 q75
                                                                                     (@Cash.Proof.left0 _ _ _ _ q36 _ _ (@Cash.Proof.both _ _ q30 q25 q6 q16 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q11 (@Cash.Proof.azl
                                                                                     (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azl _ _ _)) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q77 q79 :);
                                                                                     (Cash.Proof.hfalse q80 :) :); have q88 := (fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q8)) =>
                                                                                     have q85 := (Cash.Proof.hadd _ _ _ _ _ q67 q82 (@Cash.Proof.both _ _ _ _ q16 q8 q30 q24 _ (@Cash.Proof.left1 _ _ q30 q25 q16 _ q30 q11
                                                                                     (@Cash.Proof.azr _ _ q30)) (@Cash.Proof.left1 _ _ q24 _ q8 _ q24 q55 (@Cash.Proof.azr _ _ q24)) (@Cash.Proof.aj (Scale.R g) q5 q30 q24)) :);
                                                                                     have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q85 q86 :); (Cash.Proof.hfalse q87 :) :); (Or.elim (Or.imp q71 q74 (And.right q38)) q81 q88 :)
                                                                                   have q91 := fun (q1 : ¬q2 = qi1 + qi2) => Or.elim (Or.imp q20 q34 (Cash.Proof.neCases _ _ _ q1)) q66 q89
                                                                                   exact Classical.byContradiction q91)

@[simp] theorem pair_shift (a : g.R) : X.pair (Y.shift a) = X.pair Y + a * X.tr :=
  by (suffices q0 : ∀ (x y : Scale.R g), x * (y + a) = x * y + a * x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.stat_add _ (Joint.stat_pair _ q1 q2) (Joint.stat_mul _ a (Joint.stat_tr _ q1))
         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
         exact Joint.stat_eq _ (Joint.stat_pair _ q1 (Joint.rep_shift _ a q2)) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := qi1 * qi2 + a * qi1
                have q4 := @Scale.instIsStrictOrderedRingR g
                let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q6) rfl
                have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q7
                have q9 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q9) rfl
                have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q10
                have q12 := Cash.Proof.normAdd _ _ _ _ _ q8 q11 (@Cash.Proof.aj _ _ _ _)
                have q13 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps)
                have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q13) rfl
                have q15 := Cash.Proof.mulR _ _ _ _ _ _ q14 q7 (@Cash.Proof.ajs _ _ _ _)
                have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAdd _ _ qi2 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (@Cash.Proof.normAtom (Scale.R g) q5 a)
                  (@Cash.Proof.ajs _ _ _ _)) q15
                have q17 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q18 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 (Cash.Proof.pre a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                have q20 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q16 q19) q19
                have q21 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt (qi1 * (qi2 + a)) q2) => Cash.Proof.certify _ _ _ _ q20 q3
                have q24 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 (qi1 * (qi2 + a))) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ q16 (@Cash.Proof.normNeg _ _ q2 _ _ q12 q19) q19) q22
                have q26 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                have q27 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q26
                have q29 := fun (q25 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q28 := (Cash.Proof.hadd _ _ _ _ _ q25 q27 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q28 :)
                have q32 := fun (q1 : ¬qi1 * (qi2 + a) = q2) => have q30 := (Or.resolve_left (Or.imp q21 q24 (Cash.Proof.neCases _ _ _ q1)) q29 :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q30 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl
                  (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q31 :)
                exact Classical.byContradiction q32)
@[simp] theorem shift_pair (a : g.R) : (X.shift a).pair Y = X.pair Y + a * Y.tr :=
  by (suffices q0 : ∀ (x y : Scale.R g), (x + a) * y = x * y + a * y from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.stat_add _ (Joint.stat_pair _ q1 q2) (Joint.stat_mul _ a (Joint.stat_tr _ q2))
         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
         exact Joint.stat_eq _ (Joint.stat_pair _ (Joint.rep_shift _ a q1) q2) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := qi1 * qi2 + a * qi2
                have q4 := @Scale.instIsStrictOrderedRingR g
                let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                have q6 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q6) rfl
                have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q7
                have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 q6) rfl
                have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q9
                have q11 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)))
                have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 a) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normAtom
                  (Scale.R g) q5 qi2) (@Cash.Proof.mulL _ _ _ _ _ _ _ _ q9 q7 (@Cash.Proof.aj _ _ _ _))
                have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q14 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                have q16 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q8 q10 q11) (Cash.Proof.normNeg _ _ _ q12 q15) q15
                have q17 := fun (q3 : Cash.Proof.cmp Cash.Proof.Kind.gt ((qi1 + a) * qi2) q2) => Cash.Proof.certify _ _ _ _ q16 q3
                have q20 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 ((qi1 + a) * qi2)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ q12 (@Cash.Proof.normNeg _ _ q2 _ _
                  (Cash.Proof.normAdd _ _ _ _ _ q8 q10 q11) q15) q15) q18
                have q22 := @Cash.Proof.mzl (Scale.R g) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                have q23 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q5) q22
                have q25 := fun (q21 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q21 q23 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q24 :)
                have q28 := fun (q1 : ¬(qi1 + a) * qi2 = q2) => have q26 := (Or.resolve_left (Or.imp q17 q20 (Cash.Proof.neCases _ _ _ q1)) q25 :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q26 (@Cash.Proof.hz (Scale.R g) q5) (@Cash.Proof.azl
                  (Scale.R g) q5 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                exact Classical.byContradiction q28)
@[simp] theorem pair_smul (t : g.R) : X.pair (t • Y) = max t 0 * X.pair Y := by (suffices q0 : ∀ (x y : Scale.R g), x * (max t 0 * y) = max t 0 * (x * y) from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q3 := Joint.stat_mul _ (max t 0) (Joint.stat_pair _ q1 q2)
                                                                                    have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                                                    exact Joint.stat_eq _ (Joint.stat_pair _ q1 (Joint.rep_smul _ t q2)) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                                           rename_i qi1 qi2
                                                                                           let q2 := qi1 * (max t 0 * qi2)
                                                                                           let q3 := max t 0 * (qi1 * qi2)
                                                                                           have q5 := @Scale.instIsStrictOrderedRingR g
                                                                                           let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                                           have q7 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q7) rfl
                                                                                           have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q8
                                                                                           have q10 := Cash.Proof.preR qi1 _ _ _ 1 (Cash.Proof.preL (max t 0) _ _ _ 1 q7)
                                                                                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 (@Eq.refl Bool true)
                                                                                           have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max t 0)) q9 q11
                                                                                           have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q7) rfl
                                                                                           have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max t 0)) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q13
                                                                                           have q15 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q15) (@Eq.refl Bool true)
                                                                                           have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q14 q16
                                                                                           have q18 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps))) (⟨1, 0, 0⟩)
                                                                                             (⟨0, 1, 0⟩) rfl
                                                                                           have q19 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q17 q18) q18
                                                                                           have q20 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q19 q4
                                                                                           have q23 := fun (q21 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q17
                                                                                             (@Cash.Proof.normNeg _ _ q3 _ _ q12 q18) q18) q21
                                                                                           have q25 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                           have q26 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q25
                                                                                           have q28 := fun (q24 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q27 := (Cash.Proof.hadd _ _ _ _ _ q24 q26
                                                                                             (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q27 :)
                                                                                           have q31 := fun (q1 : ¬q2 = q3) => have q29 := (Or.resolve_left (Or.imp q20 q23 (Cash.Proof.neCases _ _ _ q1)) q28 :);
                                                                                             have q30 := (Cash.Proof.hadd _ _ _ _ _ q29 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :);
                                                                                             (Cash.Proof.hfalse q30 :)
                                                                                           exact Classical.byContradiction q31)
@[simp] theorem smul_pair (t : g.R) : (t • X).pair Y = max t 0 * X.pair Y := by (suffices q0 : ∀ (x y : Scale.R g), max t 0 * x * y = max t 0 * (x * y) from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q3 := Joint.stat_mul _ (max t 0) (Joint.stat_pair _ q1 q2)
                                                                                    have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
                                                                                    exact Joint.stat_eq _ (Joint.stat_pair _ (Joint.rep_smul _ t q1) q2) q3 (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
                                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                                           rename_i qi1 qi2
                                                                                           let q2 := max t 0 * qi1 * qi2
                                                                                           let q3 := max t 0 * (qi1 * qi2)
                                                                                           have q5 := @Scale.instIsStrictOrderedRingR g
                                                                                           let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                                           have q7 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q7) rfl
                                                                                           have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q8
                                                                                           have q10 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                           have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q10) rfl
                                                                                           have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max t 0)) q9 q11
                                                                                           have q13 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                           have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q13) rfl
                                                                                           have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (max t 0)) (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q14
                                                                                           have q16 := Cash.Proof.preL (max t 0) _ _ _ 1 (Cash.Proof.preL qi1 _ _ _ 1 q7)
                                                                                           have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                                                           have q18 := Cash.Proof.normMul _ _ _ _ _ q15 (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q17
                                                                                           have q19 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps))) (⟨1, 0, 0⟩)
                                                                                             (⟨0, 1, 0⟩) rfl
                                                                                           have q20 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q18 q19) q19
                                                                                           have q21 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q20 q4
                                                                                           have q24 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q18
                                                                                             (@Cash.Proof.normNeg _ _ q3 _ _ q12 q19) q19) q22
                                                                                           have q26 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                           have q27 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q26
                                                                                           have q29 := fun (q25 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q28 := (Cash.Proof.hadd _ _ _ _ _ q25 q27
                                                                                             (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q28 :)
                                                                                           have q32 := fun (q1 : ¬q2 = q3) => have q30 := (Or.resolve_left (Or.imp q21 q24 (Cash.Proof.neCases _ _ _ q1)) q29 :);
                                                                                             have q31 := (Cash.Proof.hadd _ _ _ _ _ q30 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :);
                                                                                             (Cash.Proof.hfalse q31 :)
                                                                                           exact Classical.byContradiction q32)

/-! ## Order and owe -/

@[simp] theorem shift_le_shift (a : g.R) : X.shift a ≤ Y.shift a ↔ X ≤ Y := by
  constructor <;> intro h <;> (first
                               | (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ y + a → x ≤ y from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : q3 + a ≤ q4 + a) => q0 _ _ q5
                                     have q7 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_le g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.rep_shift g A V X Y _ X _ a q1) (@Joint.rep_shift g A V X Y _ Y _ a q2)) h) (@Joint.last _ A V X Y
                                       (joint X Y) _ q6)
                                     exact Iff.mpr (Joint.rep_le _ q1 q2) q7); intro _ _ _)
                               | (suffices q0 : ∀ (x y : Scale.R g), x ≤ y → x + a ≤ y + a from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q3 := Joint.rep_le _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ a q2)
                                     have q7 := fun (q4 : Scale.R g) (q5 : Scale.R g) (q6 : q4 ≤ q5) => q0 _ _ q6
                                     have q8 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
                                     exact Iff.mpr q3 q8); intro _ _ _)) <;> (first
                                                                              | (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 qi2 qi3
                                                                                 have q2 := @Scale.instIsStrictOrderedRingR g
                                                                                 let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                                 have q4 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                   (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                 have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                                                 have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                                 have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a)
                                                                                   (@Cash.Proof.ajs _ _ _ _)) q8
                                                                                 have q10 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                 have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                   (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                 have q12 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q6 q10) q11
                                                                                 have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ q3 _ _ _ _ _ q5 q9 q12) qi3
                                                                                 have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q14
                                                                                 have q16 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                   (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                 have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q15 q16
                                                                                 have q19 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q14 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                                 have q22 := fun (q1 : ¬qi1 ≤ qi2) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                   (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q13 q18 q20) :)
                                                                                 exact Classical.byContradiction q22)
                                                                              | (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 qi2 qi3
                                                                                 have q2 := @Scale.instIsStrictOrderedRingR g
                                                                                 let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                                 have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q4
                                                                                 have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                   (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                 have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q5 q6
                                                                                 have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 qi3
                                                                                 have q9 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                   (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                 have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) q9
                                                                                 have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q12 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                                 have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) (@Cash.Proof.normAtom (Scale.R g) q3 a)
                                                                                   (@Cash.Proof.ajs _ _ _ _)) q13
                                                                                 have q15 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                 have q16 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                   (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                 have q17 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q11 q15) q16
                                                                                 have q19 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q20 := Cash.Proof.both _ _ _ _ _ _ _ q19 q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                                 have q22 := fun (q1 : ¬qi1 + a ≤ qi2 + a) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q14 q17)
                                                                                   (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q18 q20) :)
                                                                                 exact Classical.byContradiction q22))
theorem owe_eq (a : g.R) : X.owe Y a = (X.shift a ⊔ Y).tr - Y.tr := rfl
@[simp] theorem owe_eq_zero (a : g.R) : X.owe Y a = 0 ↔ X.shift a ≤ Y := by
  constructor <;> intro h <;> (first
                               | (focus (suffices q00 : (∀ (x y : Scale.R g), 0 ≤ max (x - y + a) 0) ∧ (∀ (x y : Scale.R g), max (x - y + a) 0 = 0 → x + a ≤ y) from (by
                                     obtain ⟨q0, q01⟩ := q00
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                     have q6 := Joint.scalarEq _ (Joint.stat_owe _ a q1 q2) (@Joint.stat_zero g A V X Y (joint X Y)) h (@Joint.last _ A V X Y (joint X Y) _ q5)
                                     have q10 := fun (q7 : Scale.R g) (q8 : Scale.R g) (q9 : max (q7 - q8 + a) 0 = 0) => q01 _ _ q9
                                     have q11 := Joint.peel _ _ q6 (@Joint.last _ A V X Y (joint X Y) _ q10)
                                     exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ a q1) q2) q11); refine ⟨?_, ?_⟩; intro _ _; rotate_left; intro _ _ _; rotate_left))
                               | (suffices q0 : ∀ (x y : Scale.R g), x + a ≤ y → max (x - y + a) 0 = 0 from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                     have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : q3 + a ≤ q4) => q0 _ _ q5
                                     have q7 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_le g _ _ _ _ _ _ _ X Y _ _ _ Y _ (@Joint.rep_shift g A V X Y _ X _ a q1) q2) h) (@Joint.last _ A V X Y (joint X Y) _ q6)
                                     exact Joint.stat_eq _ (Joint.stat_owe _ a q1 q2) (@Joint.stat_zero g A V X Y (joint X Y)) q7); intro _ _ _)) <;> 
                                                   (first
                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2
                                                       have q2 := @Scale.instIsStrictOrderedRingR g
                                                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                       have q4 := @Cash.Rules.max_rule (Scale.R g) q3 (qi1 - qi2 + a) 0
                                                       have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                         (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left (And.right q4))
                                                       have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (max (qi1 - qi2 + a) 0)
                                                       have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps))
                                                       have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                                                       have q12 := fun (q1 : ¬0 ≤ max (qi1 - qi2 + a) 0) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                         (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q5 q10 q7) :)
                                                       exact Classical.byContradiction q12)
                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2 qi3
                                                       have q2 := @Scale.instIsStrictOrderedRingR g
                                                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                       have q4 := @Cash.Proof.normAtom (Scale.R g) q3 (max (qi1 - qi2 + a) 0)
                                                       have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (qi1 - qi2 + a) 0) 1 Cash.Proof.eps))
                                                       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                                                       have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q7 qi3
                                                       have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q9
                                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.ajs _ _ _ _)) q10
                                                         (@Cash.Proof.aj _ _ _ _)
                                                       have q13 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) q10 (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q3 a)
                                                         (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                       have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                       have q17 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q13 q18) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                       have q20 := @Cash.Rules.max_rule (Scale.R g) q3 (qi1 - qi2 + a) 0
                                                       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.left q20)
                                                       have q24 := fun (q1 : ¬qi1 + a ≤ qi2) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.Proof.hadd _ _ _ _ _ q12 q21
                                                         (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q16 (@Cash.Proof.right0 _ _ _ _ _ _ _ q17 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azl _ _ _)) :);
                                                         have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q22 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) :); (Cash.Proof.hfalse q23 :)
                                                       exact Classical.byContradiction q24)
                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2 qi3
                                                       let q2 := qi1 - qi2 + a
                                                       let q3 := max q2 0
                                                       have q4 := @Scale.instIsStrictOrderedRingR g
                                                       let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                                       have q6 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q7 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := Cash.Proof.both _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                                                       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.ajs _ _ _ _)) q8
                                                       have q10 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                         (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)))
                                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q9 q10
                                                       have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 qi3
                                                       have q14 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q14
                                                       let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                       let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                       have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q15 (@Cash.Proof.aj (Scale.R g) q5 q16 q17)
                                                       have q19 := @Cash.Proof.ajs (Scale.R g) q5 q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                       let q20 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q16
                                                       have q21 := Cash.Proof.left0 _ _ _ _ _ q19 (@Cash.Proof.aj (Scale.R g) q5 q20 q17)
                                                       have q22 := Cash.Proof.normAdd _ _ _ _ _ q18 (@Cash.Proof.normAtom (Scale.R g) q5 a) q21
                                                       let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                       have q24 := @Cash.Proof.cLeaf (Scale.R g) q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q24
                                                       let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                                       have q27 := @Cash.Proof.aj (Scale.R g) q5 q20 (Cash.Proof.node q26 q17)
                                                       have q28 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q17 q26) q27
                                                       have q30 := fun (q13 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q25 q28) q13
                                                       have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) q25 (@Cash.Proof.azl (Scale.R g) q5 q26)
                                                       have q34 := fun (q31 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q31
                                                       have q35 := And.right (@Cash.Rules.max_rule (Scale.R g) q5 q2 0)
                                                       have q38 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q32 q37
                                                       have q41 := fun (q39 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3)
                                                         (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q39
                                                       have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
                                                         (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q35)
                                                       have q44 := @Cash.Proof.cLeaf (Scale.R g) q5 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q46 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.gt q26) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q42 q43 q44)
                                                       have q53 := fun (q1 : ¬q3 = 0) => have q47 := (Or.resolve_left (Or.imp q38 q41 (Cash.Proof.neCases _ _ _ q1)) q46 :); have q49 := (fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.eq q26) =>
                                                         Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q36 q47 q44) :); have q50 := (Or.resolve_right (Or.imp q30 q34 (And.right q35)) q49 :); have q51 := (Cash.Proof.hadd _ _ _ _ _ q50 q47
                                                         (@Cash.Proof.left1 _ _ q20 _ _ q17 _ (@Cash.Proof.left0 _ _ q26 q17 _ _ q17 q44 (@Cash.Proof.azl _ _ q17)) (@Cash.Proof.aj (Scale.R g) q5 q20 q17)) :);
                                                         have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q51 (@Cash.Proof.both _ _ _ _ q20 q17 _ _ _ (@Cash.Proof.both _ _ _ _ _ q16 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                                                         (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) q14 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q52 :)
                                                       exact Classical.byContradiction q53))
@[simp] theorem owe_self (a : g.R) : X.owe X a = max a 0 * V.mass := by (suffices q0 : ∀ (x y : Scale.R g), max (x - x + a) 0 = max a 0 * 1 from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                            have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                            have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                            exact Joint.stat_eq _ (Joint.stat_owe _ a q1 q1) (Joint.stat_mul _ (max a 0) q2) (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
                                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 _
                                                                                 let q2 := qi1 - qi1 + a
                                                                                 let q3 := max q2 0
                                                                                 let q4 := max a 0 * 1
                                                                                 have q6 := @Scale.instIsStrictOrderedRingR g
                                                                                 let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                                                 let q8 := Cash.Proof.pre (max a 0) 1 Cash.Proof.eps
                                                                                 have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q8) rfl
                                                                                 have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (max a 0)) (@Cash.Proof.normOne (Scale.R g) q7) q9
                                                                                 let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                 have q12 := @Cash.Proof.cLeaf (Scale.R g) q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q12
                                                                                 let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                                 have q15 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q14
                                                                                 have q17 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ q7 _ _ _ _ _ q10 q13 q15) q5
                                                                                 have q19 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                                 have q21 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q20
                                                                                 have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (Cash.Proof.normNeg _ _ _ q10 q19) q21
                                                                                 have q23 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q22 q18
                                                                                 have q27 := fun (q25 : max a 0 = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ a _ _ q20 _ (@Cash.Proof.normAtom _ _ a)
                                                                                   (@Cash.Proof.normNeg _ _ _ _ q20 (@Cash.Proof.normAtom (Scale.R g) q7 (max a 0)) q19) (@Cash.Proof.ajs _ _ _ q20)) q25
                                                                                 have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.normNeg _ _ _ _ q20 (@Cash.Proof.normAtom (Scale.R g) q7
                                                                                   (max a 0)) q19) (@Cash.Proof.azl (Scale.R g) q7 q20)
                                                                                 have q31 := fun (q28 : max a 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q28
                                                                                 have q32 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 a 0)
                                                                                 let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                 have q35 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q35
                                                                                 have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q36 q35
                                                                                 have q38 := Cash.Proof.normAdd _ _ _ _ _ q37 (@Cash.Proof.normAtom (Scale.R g) q7 a) (@Cash.Proof.azl (Scale.R g) q7 q34)
                                                                                 have q39 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (Cash.Proof.normNeg _ _ _ q38 q39) (@Cash.Proof.aj _ _ _ _)
                                                                                 have q41 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 q2 0)
                                                                                 have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 q41
                                                                                 have q46 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 q2 0)
                                                                                 have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3)
                                                                                   (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q46)
                                                                                 have q50 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q14)) => have q44 := (fun
                                                                                   (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q34)) => have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42
                                                                                   (@Cash.Proof.hadd _ _ _ _ _ _ _ q24 q33 (@Cash.Proof.both _ _ _ q14 q20 q34 _ _ _ q19 (@Cash.Proof.aj _ _ q14 q34) (@Cash.Proof.azl _ _ _)))
                                                                                   (@Cash.Proof.both _ _ _ _ q14 q34 _ _ _ q12 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q43 :) :); have q49 := (fun
                                                                                   (q45 : Cash.Proof.Holds Cash.Proof.Kind.eq q20) => have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.hadd _ _ _ _ _ q20 q14 q24 q45
                                                                                   (@Cash.Proof.left0 _ _ _ q14 q20 _ q14 q19 (@Cash.Proof.azl _ _ q14))) q12 :); (Cash.Proof.hfalse q48 :) :);
                                                                                   (Or.elim (Or.imp q27 q31 (And.right q32)) q44 q49 :)
                                                                                 have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (max a 0))
                                                                                   (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q32)
                                                                                 have q55 := fun (q53 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 q34 q14 _ q38 q13
                                                                                   (@Cash.Proof.ajs _ _ q34 q14)) q53
                                                                                 have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) q13 (@Cash.Proof.azl (Scale.R g) q7 q14)
                                                                                 have q59 := fun (q56 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q56
                                                                                 have q61 := And.left (@Cash.Rules.max_rule (Scale.R g) q7 a 0)
                                                                                 have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (max a 0))
                                                                                   (@Cash.Proof.normNeg _ _ a q34 _ (@Cash.Proof.normAtom (Scale.R g) q7 a) q39) (@Cash.Proof.aj _ _ _ _)) q61
                                                                                 have q69 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11))) =>
                                                                                   have q63 := (Cash.Proof.hadd _ _ _ _ _ q51 q62 (@Cash.Proof.both _ _ q20 _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q8 _ _ rfl) (@Cash.Proof.aj _ _ _ _)
                                                                                   (@Cash.Proof.azl _ _ _)) :); have q65 := (fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q14 q34)) =>
                                                                                   have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q63 (@Cash.Proof.both _ _ q14 q34 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) q39
                                                                                   (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q64 :) :); have q66 := (Or.resolve_left (Or.imp q55 q59 (And.right q46)) q65 :);
                                                                                   have q67 := (Cash.Proof.hadd _ _ _ _ _ q51 q66 (@Cash.Proof.left1 _ _ q20 _ q14 _ q20 q12 (@Cash.Proof.azr _ _ q20)) :);
                                                                                   have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q67 q19 :); (Cash.Proof.hfalse q68 :)
                                                                                 have q71 := fun (q1 : ¬q3 = q4) => Or.elim (Or.imp q17 q23 (Cash.Proof.neCases _ _ _ q1)) q50 q69
                                                                                 exact Classical.byContradiction q71)
theorem owe_neg (a : g.R) : X.owe Y a - Y.owe X (-a) = X.tr - Y.tr + a * V.mass :=
  by (suffices q0 : ∀ (x y : Scale.R g), max (x - y + a) 0 - max (y - x + -a) 0 = x - y + a * 1 from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.stat_sub _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
         have q4 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
         exact Joint.stat_eq _ (@Joint.stat_sub g A V X Y _ _ _ _ _ (@Joint.stat_owe g A V X Y _ X Y _ _ a (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _)) (@Joint.stat_owe g A V X Y _ Y X _ _ _
           (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _) (@Joint.rep_X g _ _ _ _ _ _ _ X Y _))) (Joint.stat_add _ q3 (Joint.stat_mul _ a q4)) (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := qi1 - qi2 + a
                let q3 := max q2 0
                let q4 := qi2 - qi1 + -a
                let q5 := max q4 0
                let q6 := q3 - q5
                let q7 := qi1 - qi2 + a * 1
                have q9 := @Scale.instIsStrictOrderedRingR g
                let q10 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
                let q11 := Cash.Proof.pre a 1 Cash.Proof.eps
                have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
                have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 a) (@Cash.Proof.normOne (Scale.R g) q10) q12
                have q14 := @Cash.Proof.cLeaf (Scale.R g) q10 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 qi2) q14
                let q16 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 qi1) q15 (@Cash.Proof.aj (Scale.R g) q10 q17 q18)
                have q20 := @Cash.Proof.aj (Scale.R g) q10 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                let q21 := Cash.Proof.node q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                have q22 := Cash.Proof.left1 _ _ _ _ _ q20 (@Cash.Proof.aj (Scale.R g) q10 q17 q21)
                let q23 := Cash.Proof.pre q5 1 Cash.Proof.eps
                have q24 := @Cash.Proof.cLeaf (Scale.R g) q10 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q24
                let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
                let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q25 (@Cash.Proof.ajs (Scale.R g) q10 q27 q28)
                have q30 := @Cash.Proof.cLeaf (Scale.R g) q10 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q31 := @Cash.Proof.cLeaf (Scale.R g) q10 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q19 q13 q22) (Cash.Proof.normNeg _ _ _ q29 q32) (@Cash.Proof.both _ _ q17 q21 _ _ _ _ _ (@Cash.Proof.aj _ _ q17 _) (@Cash.Proof.ajs _ _ q21 _)
                  (@Cash.Proof.aj _ _ _ _))
                have q34 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q33 q8
                have q36 := @Cash.Proof.cLeaf (Scale.R g) q10 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q37 := @Cash.Proof.cLeaf (Scale.R g) q10 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q38 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q40 := Cash.Proof.both _ _ _ _ _ _ _ q36 q39 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q41 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q19 q13 q22) q40
                have q42 := Cash.Proof.normSub _ _ _ _ _ q29 q41 (@Cash.Proof.both _ _ q28 q27 _ _ _ _ _ (@Cash.Proof.ajs _ _ q28 _) (@Cash.Proof.aj _ _ q27 _) (@Cash.Proof.aj _ _ _ _))
                have q43 := fun (q35 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ q42 q35
                let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                let q46 := Cash.Proof.node q45 q21
                have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normSub _ _ qi2 qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 qi2) (@Cash.Proof.normNeg _ _ qi1 q17 _ (@Cash.Proof.normAtom
                  (Scale.R g) q10 qi1) q36) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom (Scale.R g) q10 a) q38) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) q25
                  (@Cash.Proof.left0 _ _ _ _ q28 _ _ (@Cash.Proof.aj _ _ _ q28) (@Cash.Proof.aj _ _ _ _))
                have q50 := fun (q47 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q48 q47
                have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q25 (@Cash.Proof.azl (Scale.R g) q10 q28)
                have q54 := fun (q51 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q52 q51
                have q55 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q4 0)
                let q57 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q28
                let q58 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q59 (@Cash.Proof.azr (Scale.R g) q10 q27)
                have q61 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
                have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 (And.left q61)
                have q67 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
                have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 q2 q27 _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) (@Cash.Proof.normNeg _ _ q2 _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ q19
                  (@Cash.Proof.normAtom (Scale.R g) q10 a) q22) q40) (@Cash.Proof.right1 _ _ _ q58 q27 _ _ (@Cash.Proof.aj _ _ q27 q58) (@Cash.Proof.aj _ _ _ _))) q67
                have q70 := @Cash.Proof.cLeaf (Scale.R g) q10 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q71 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q72 := Cash.Proof.both _ _ _ _ _ _ _ q14 q71 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q73 := Cash.Proof.both _ _ _ _ _ _ _ q31 q72 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                let q74 := Cash.Proof.node q27 q58
                have q75 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q74 q17 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q73 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q78 := fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)) q46)) => have q65 := (fun (q56 : Cash.Proof.Holds Cash.Proof.Kind.eq
                  (Cash.Proof.node q57 q58)) => have q63 := (Cash.Proof.hadd _ _ _ _ _ q44 q56 (@Cash.Proof.both _ _ _ q46 q57 q58 _ q45 q45 (@Cash.Proof.both _ _ q17 _ _ q28 _ _ _ q36 q24 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z))
                  (@Cash.Proof.left1 _ _ q45 q21 q58 _ q45 q39 (@Cash.Proof.azr _ _ q45)) (@Cash.Proof.azl _ _ q45)) :); have q64 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q63 q31 :); (Cash.Proof.hfalse q64 :) :); have q77 := (fun
                  (q66 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) => have q69 := (Cash.Proof.hadd _ _ _ _ _ q44 q66 (@Cash.Proof.left0 _ _ _ q46 q28 q17 _ (@Cash.Proof.left1 _ _ q17 _ q28 _ q17 q24 (@Cash.Proof.azr _ _ q17))
                  (@Cash.Proof.aj _ _ q17 q46)) :); have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q68 q69 q75 :); (Cash.Proof.hfalse q76 :) :); (Or.elim (Or.imp q50 q54 (And.right q55)) q65 q77 :)
                have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q59 (@Cash.Proof.azr _ _ _)) (And.left q55)
                have q83 := fun (q81 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q45 _ (@Cash.Proof.normAdd _ _ _ a _ _ _ q19 (@Cash.Proof.normAtom (Scale.R g) q10 a) q22)
                  (@Cash.Proof.normNeg _ _ q3 q27 q45 (@Cash.Proof.normAtom (Scale.R g) q10 q3) q31) (@Cash.Proof.left1 _ _ q17 q21 q45 q46 _ (@Cash.Proof.ajs _ _ q21 q45) (@Cash.Proof.aj _ _ q17 q46))) q81
                have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q31
                have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q85 (@Cash.Proof.azl (Scale.R g) q10 q45)
                have q88 := fun (q84 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 q84
                have q90 := Cash.Proof.both _ _ _ _ _ _ _ q70 q72 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
                have q91 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normSub _ _ qi2 qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 qi2) (@Cash.Proof.normNeg _ _ qi1 q17 _ (@Cash.Proof.normAtom
                  (Scale.R g) q10 qi1) q36) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normNeg _ _ a _ _ (@Cash.Proof.normAtom (Scale.R g) q10 a) q38) (@Cash.Proof.left1 _ _ _ _ _ q58 _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ q58))) q90
                have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q91 (@Cash.Proof.right0 _ _ q17 q21 _ _ _ (@Cash.Proof.ajs _ _ _ q17) (@Cash.Proof.aj _ _ _ q21))
                have q93 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q4 0)
                have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 q93
                have q96 := @Cash.Proof.cLeaf (Scale.R g) q10 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q100 := Cash.Proof.left0 _ _ _ _ _ q70 (@Cash.Proof.azl (Scale.R g) q10 q28)
                have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q73 (@Cash.Proof.azr (Scale.R g) q10 q28)
                have q103 := fun (q79 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q57 q74)) => have q95 := (Cash.Proof.hadd _ _ _ _ _ q79 q94 (@Cash.Proof.both _ _ q57 q74 _ q21 _ q27 q27
                  (@Cash.Proof.both _ _ _ q28 q17 _ _ _ _ q70 q30 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.left1 _ _ q27 q58 q21 _ q27 q72 (@Cash.Proof.azr (Scale.R g) q10 q27)) (@Cash.Proof.azl _ _ q27)) :);
                  have q98 := (fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) => have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 q95 q96 :); (Cash.Proof.hfalse q97 :) :); have q99 := (Or.resolve_right (Or.imp q83 q88
                  (And.right q61)) q98 :); have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 (Cash.Proof.hadd _ _ _ _ _ q79 q99 q101) q24 :); (Cash.Proof.hfalse q102 :)
                have q105 := fun (q1 : ¬q6 = q7) => Or.elim (Or.imp q34 q43 (Cash.Proof.neCases _ _ _ q1)) q78 q103
                exact Classical.byContradiction q105)
theorem owe_shift (a b : g.R) : (X.shift b).owe Y a = X.owe Y (a+b) := by (suffices q0 : ∀ (x y : Scale.R g), max (x + b - y + a) 0 = max (x - y + (a + b)) 0 from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                              have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                              have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                              exact Joint.stat_eq _ (Joint.stat_owe _ a (Joint.rep_shift _ b q1) q2) (Joint.stat_owe _ (a + b) q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
                                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1 qi2
                                                                                     let q2 := qi1 + b - qi2 + a
                                                                                     let q3 := max q2 0
                                                                                     let q4 := qi1 - qi2 + (a + b)
                                                                                     let q5 := max q4 0
                                                                                     have q7 := @Scale.instIsStrictOrderedRingR g
                                                                                     let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                                                                                     let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                     have q10 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q10
                                                                                     let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                                     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                                     let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                                     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q11 (@Cash.Proof.aj (Scale.R g) q8 q13 q14)
                                                                                     have q16 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => @Cash.Proof.certify _ q8 _ _ _ _ q15 q6
                                                                                     have q18 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q18
                                                                                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                                     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                                     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q19 (@Cash.Proof.ajs (Scale.R g) q8 q20 q21)
                                                                                     have q23 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q22 q17
                                                                                     let q26 := max q4 0
                                                                                     have q27 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q27
                                                                                     let q29 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                                                     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                                                     let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q28 (@Cash.Proof.aj (Scale.R g) q8 q30 q31)
                                                                                     let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                     have q35 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.normAtom (Scale.R g) q8 b) (@Cash.Proof.aj
                                                                                       (Scale.R g) q8 q33 q34)
                                                                                     have q36 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q30 q33) (@Cash.Proof.ajs (Scale.R g) q8 q31 q34) (@Cash.Proof.aj _ _ _ _)
                                                                                     have q37 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q32 q35 q36) q19 (@Cash.Proof.left0 _ _ _ _ q21 _ _
                                                                                       (@Cash.Proof.left1 _ _ q30 q33 q21 _ _ (@Cash.Proof.aj _ _ q33 q21) (@Cash.Proof.aj _ _ q30 _)) (@Cash.Proof.aj _ _ _ _))
                                                                                     have q39 := fun (q25 : q26 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 q25
                                                                                     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q19 (@Cash.Proof.azl (Scale.R g) q8 q21)
                                                                                     have q43 := fun (q40 : q26 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 q40
                                                                                     have q44 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                                                                                     let q46 := Cash.Proof.node q34 q31
                                                                                     have q47 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ q31 _ (@Cash.Proof.normAdd _ _ qi1 b q30 q34 _ (@Cash.Proof.normAtom
                                                                                       (Scale.R g) q8 qi1) (@Cash.Proof.normAtom (Scale.R g) q8 b) (@Cash.Proof.aj _ _ q30 q34)) q28 (@Cash.Proof.left1 _ _ q30 q34 q31 q46 _
                                                                                       (@Cash.Proof.aj _ _ q34 q31) (@Cash.Proof.aj _ _ q30 q46))) (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.left0 _ _ q30 q46 q33 _ _
                                                                                       (@Cash.Proof.aj (Scale.R g) q8 q30 q33) (@Cash.Proof.aj _ _ _ q46))
                                                                                     have q48 := @Cash.Proof.cLeaf (Scale.R g) q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q49 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q51 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q52 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q54 := Cash.Proof.both _ _ _ _ _ _ _ q50 q53 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q47 q54) (@Cash.Proof.right1 _ _ _ _ q20 _ _
                                                                                       (@Cash.Proof.aj _ _ q20 _) (@Cash.Proof.aj _ _ _ _))
                                                                                     have q56 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                                                                                     have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q56
                                                                                     have q58 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q30 _ q13 q33 _ (@Cash.Proof.right1 _ _ q33 q21 q13 _ q33 q18 (@Cash.Proof.azr _ _ q33))
                                                                                       (@Cash.Proof.aj (Scale.R g) q8 q30 q33)) (@Cash.Proof.aj (Scale.R g) q8 q14 q46) (@Cash.Proof.aj _ _ _ _)
                                                                                     have q59 := @Cash.Proof.cLeaf (Scale.R g) q8 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q60 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q62 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q27 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q10 q63 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q65 := Cash.Proof.both _ _ _ _ _ _ _ q61 q64 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                     have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q69 (@Cash.Proof.azr (Scale.R g) q8 q20)
                                                                                     have q71 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                                                                                     have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (And.left q71)
                                                                                     have q75 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q13 q14)) => have q67 := (fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                       (Cash.Proof.node (Cash.Proof.node q30 (Cash.Proof.node q33 q21)) q46)) => have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q57
                                                                                       (Cash.Proof.hadd _ _ _ _ _ q24 q45 q58) q65 :); (Cash.Proof.hfalse q66 :) :); have q74 := (fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) =>
                                                                                       have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 (@Cash.Proof.hadd _ _ _ _ _ q21 q14 q24 q68 (@Cash.Proof.left0 _ _ q13 q14 q21 _ q14 q18
                                                                                       (@Cash.Proof.azl _ _ q14))) q10 :); (Cash.Proof.hfalse q73 :) :); (Or.elim (Or.imp q39 q43 (And.right q44)) q67 q74 :)
                                                                                     have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q69 (@Cash.Proof.azr (Scale.R g) q8 q13)
                                                                                     have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 (And.left q44)
                                                                                     let q80 := max q2 0
                                                                                     have q82 := fun (q79 : q80 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q14 _ q47 q11
                                                                                       (@Cash.Proof.left1 _ _ _ q46 q14 _ _ (@Cash.Proof.ajs _ _ q46 q14) (@Cash.Proof.aj _ _ _ _))) q79
                                                                                     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q11 (@Cash.Proof.azl (Scale.R g) q8 q14)
                                                                                     have q86 := fun (q83 : q80 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q84 q83
                                                                                     have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (@Cash.Proof.normNeg _ _ q4 _ _
                                                                                       (Cash.Proof.normAdd _ _ _ _ _ q32 q35 q36) q54) (@Cash.Proof.right0 _ _ _ _ q13 _ _ (@Cash.Proof.right1 _ _ _ _ q13 _ _ (@Cash.Proof.ajs _ _ q13 _)
                                                                                       (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                                     have q89 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                                                                                     have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 q89
                                                                                     have q91 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                     have q93 := Cash.Proof.right1 _ _ _ _ _ q91 (@Cash.Proof.azr (Scale.R g) q8 q92)
                                                                                     let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                                                                     let q95 := Cash.Proof.node q94 q92
                                                                                     have q96 := @Cash.Proof.right1 (Scale.R g) _ q94 (Cash.Proof.node q92 q13) q21 q92 q95 q93 (@Cash.Proof.aj (Scale.R g) q8 q94 q92)
                                                                                     let q97 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                     have q98 := @Cash.Proof.aj (Scale.R g) q8 q95 (Cash.Proof.node q20 q97)
                                                                                     have q99 := Cash.Proof.both _ _ _ _ _ _ _ q96 (@Cash.Proof.aj (Scale.R g) q8 q20 q97) q98
                                                                                     have q103 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q104 := Cash.Proof.right1 _ _ _ _ _ q103 (@Cash.Proof.azr (Scale.R g) q8 q21)
                                                                                     have q106 := fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q21 q20)) => have q101 := (fun (q87 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                       (Cash.Proof.node (Cash.Proof.node q30 q33) (Cash.Proof.node q14 q46))) => have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87
                                                                                       (Cash.Proof.hadd _ _ _ _ _ q76 q90 q99) (@Cash.Proof.both _ _ _ _ q95 _ _ _ _ q50 (@Cash.Proof.both _ _ q14 q46 q20 q97 _ _ _
                                                                                       (@Cash.Proof.cLeaf _ _ q9 _ _ rfl) q53 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :);
                                                                                       (Cash.Proof.hfalse q100 :) :); have q102 := (Or.resolve_left (Or.imp q82 q86 (And.right q71)) q101 :);
                                                                                       have q105 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 (Cash.Proof.hadd _ _ _ _ _ q102 q76 q104) q18 :); (Cash.Proof.hfalse q105 :)
                                                                                     have q108 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q16 q23 (Cash.Proof.neCases _ _ _ q1)) q75 q106
                                                                                     exact Classical.byContradiction q108)
theorem owe_shift_right (a b : g.R) : X.owe (Y.shift b) a = X.owe Y (a-b) := by (suffices q0 : ∀ (x y : Scale.R g), max (x - (y + b) + a) 0 = max (x - y + (a - b)) 0 from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                                    have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
                                                                                    exact Joint.stat_eq _ (Joint.stat_owe _ a q1 (Joint.rep_shift _ b q2)) (Joint.stat_owe _ (a - b) q1 q2) (@Joint.last _ A V X Y
                                                                                      (joint X Y) _ q5)); intro _ _); 
                                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                                           rename_i qi1 qi2
                                                                                           let q2 := qi1 - (qi2 + b) + a
                                                                                           let q3 := max q2 0
                                                                                           let q4 := qi1 - qi2 + (a - b)
                                                                                           let q5 := max q4 0
                                                                                           have q7 := @Scale.instIsStrictOrderedRingR g
                                                                                           let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                                                                                           let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                           have q10 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q10
                                                                                           let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                                           let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                                           let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q11 (@Cash.Proof.aj (Scale.R g) q8 q13 q14)
                                                                                           have q16 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => @Cash.Proof.certify _ q8 _ _ _ _ q15 q6
                                                                                           have q18 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q18
                                                                                           let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                                           let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                                           have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q19 (@Cash.Proof.ajs (Scale.R g) q8 q20 q21)
                                                                                           have q23 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q22 q17
                                                                                           let q26 := max q4 0
                                                                                           have q27 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q27
                                                                                           let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                           let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                           have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q28 (@Cash.Proof.aj (Scale.R g) q8 q29 q30)
                                                                                           have q32 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 b) q32
                                                                                           let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                           let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                                                           have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 a) q33 (@Cash.Proof.aj (Scale.R g) q8 q34 q35)
                                                                                           have q37 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q29 q34) (@Cash.Proof.aj (Scale.R g) q8 q30 q35) (@Cash.Proof.aj _ _ _ _)
                                                                                           have q38 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q31 q36 q37) q19 (@Cash.Proof.left0 _ _ _ _ q21 _ _
                                                                                             (@Cash.Proof.left1 _ _ q29 q34 q21 _ _ (@Cash.Proof.aj _ _ q34 q21) (@Cash.Proof.aj _ _ q29 _)) (@Cash.Proof.aj _ _ _ _))
                                                                                           have q40 := fun (q25 : q26 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q25
                                                                                           have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q19 (@Cash.Proof.azl (Scale.R g) q8 q21)
                                                                                           have q44 := fun (q41 : q26 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q41
                                                                                           have q45 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                                                                                           let q47 := Cash.Proof.node q30 q35
                                                                                           have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) (@Cash.Proof.normNeg _ _ _ _ q47
                                                                                             (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) (@Cash.Proof.normAtom (Scale.R g) q8 b) (@Cash.Proof.aj _ _ _ _))
                                                                                             (@Cash.Proof.both _ _ _ _ q30 q35 _ _ _ q27 q32 (@Cash.Proof.azl _ _ _))) (@Cash.Proof.aj (Scale.R g) q8 q29 q47)
                                                                                           have q49 := Cash.Proof.normAdd _ _ _ _ _ q48 (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.left0 _ _ q29 q47 q34 _ _ (@Cash.Proof.aj
                                                                                             (Scale.R g) q8 q29 q34) (@Cash.Proof.aj _ _ _ q47))
                                                                                           have q50 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q51 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                           have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                           have q53 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           have q54 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                           have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                           have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q49 q56)
                                                                                             (@Cash.Proof.right1 _ _ _ _ q20 _ _ (@Cash.Proof.aj _ _ q20 _) (@Cash.Proof.aj _ _ _ _))
                                                                                           have q58 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                                                                                           have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q58
                                                                                           have q60 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q29 _ q13 q34 _ (@Cash.Proof.right1 _ _ q34 q21 q13 _ q34 q18
                                                                                             (@Cash.Proof.azr _ _ q34)) (@Cash.Proof.aj (Scale.R g) q8 q29 q34)) (@Cash.Proof.aj (Scale.R g) q8 q14 q47) (@Cash.Proof.aj _ _ _ _)
                                                                                           have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                           have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q64 (@Cash.Proof.azr (Scale.R g) q8 q20)
                                                                                           have q66 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                                                                                           have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (And.left q66)
                                                                                           have q70 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q13 q14)) => have q62 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                             (Cash.Proof.node (Cash.Proof.node q29 (Cash.Proof.node q34 q21)) q47)) => have q61 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59
                                                                                             (Cash.Proof.hadd _ _ _ _ _ q24 q46 q60) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ q29 q34 _ _ _
                                                                                             (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))
                                                                                             (@Cash.Proof.both _ _ q20 _ q14 q47 _ _ _ q10 (@Cash.Proof.both _ _ _ _ q30 q35 _ _ _ q27 q32 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))
                                                                                             (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q61 :) :); have q69 := (fun
                                                                                             (q63 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67
                                                                                             (@Cash.Proof.hadd _ _ _ _ _ q21 q14 q24 q63 (@Cash.Proof.left0 _ _ q13 q14 q21 _ q14 q18 (@Cash.Proof.azl _ _ q14))) q10 :);
                                                                                             (Cash.Proof.hfalse q68 :) :); (Or.elim (Or.imp q40 q44 (And.right q45)) q62 q69 :)
                                                                                           have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q64 (@Cash.Proof.azr (Scale.R g) q8 q13)
                                                                                           have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 (And.left q45)
                                                                                           let q75 := max q2 0
                                                                                           have q77 := fun (q74 : q75 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q14 _ q49 q11
                                                                                             (@Cash.Proof.left1 _ _ _ q47 q14 _ _ (@Cash.Proof.ajs _ _ q47 q14) (@Cash.Proof.aj _ _ _ _))) q74
                                                                                           have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q11 (@Cash.Proof.azl (Scale.R g) q8 q14)
                                                                                           have q81 := fun (q78 : q75 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q78
                                                                                           have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (@Cash.Proof.normNeg _ _ q4 _ _
                                                                                             (Cash.Proof.normAdd _ _ _ _ _ q31 q36 q37) q56) (@Cash.Proof.right0 _ _ _ _ q13 _ _ (@Cash.Proof.right1 _ _ _ _ q13 _ _ (@Cash.Proof.ajs _ _ q13 _)
                                                                                             (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                                           have q84 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                                                                                           have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q84
                                                                                           have q86 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                                                           have q88 := Cash.Proof.right1 _ _ _ _ _ q86 (@Cash.Proof.azr (Scale.R g) q8 q87)
                                                                                           let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                           let q90 := Cash.Proof.node q89 q87
                                                                                           have q91 := @Cash.Proof.right1 (Scale.R g) _ q89 (Cash.Proof.node q87 q13) q21 q87 q90 q88 (@Cash.Proof.aj (Scale.R g) q8 q89 q87)
                                                                                           let q92 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                             (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                                           have q93 := @Cash.Proof.aj (Scale.R g) q8 q90 (Cash.Proof.node q20 q92)
                                                                                           have q94 := Cash.Proof.both _ _ _ _ _ _ _ q91 (@Cash.Proof.aj (Scale.R g) q8 q20 q92) q93
                                                                                           have q98 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                           have q99 := Cash.Proof.right1 _ _ _ _ _ q98 (@Cash.Proof.azr (Scale.R g) q8 q21)
                                                                                           have q101 := fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q21 q20)) => have q96 := (fun (q82 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                             (Cash.Proof.node (Cash.Proof.node q29 q34) (Cash.Proof.node q14 q47))) => have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82
                                                                                             (Cash.Proof.hadd _ _ _ _ _ q71 q85 q94) (@Cash.Proof.both _ _ _ _ q90 _ _ _ _ q52 (@Cash.Proof.both _ _ q14 q47 q20 q92 _ _ _
                                                                                             (@Cash.Proof.cLeaf _ _ q9 _ _ rfl) q55 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :);
                                                                                             (Cash.Proof.hfalse q95 :) :); have q97 := (Or.resolve_left (Or.imp q77 q81 (And.right q66)) q96 :);
                                                                                             have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.hadd _ _ _ _ _ q97 q71 q99) q18 :); (Cash.Proof.hfalse q100 :)
                                                                                           have q103 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q16 q23 (Cash.Proof.neCases _ _ _ q1)) q70 q101
                                                                                           exact Classical.byContradiction q103)
@[simp] theorem owe_shift_shift (a b : g.R) : (X.shift b).owe (Y.shift b) a = X.owe Y a :=
  by (suffices q0 : ∀ (x y : Scale.R g), max (x + b - (y + b) + a) 0 = max (x - y + a) 0 from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
         have q3 := Joint.stat_owe _ a (Joint.rep_shift _ b q1) (Joint.rep_shift _ b q2)
         have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
         exact Joint.stat_eq _ q3 (Joint.stat_owe _ a q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
               (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := qi1 + b - (qi2 + b) + a
                let q3 := max q2 0
                let q4 := qi1 - qi2 + a
                let q5 := max q4 0
                have q7 := @Scale.instIsStrictOrderedRingR g
                let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                let q9 := Cash.Proof.pre q3 1 Cash.Proof.eps
                have q10 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q10
                let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
                let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q11 (@Cash.Proof.aj (Scale.R g) q8 q13 q14)
                have q16 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => @Cash.Proof.certify _ q8 _ _ _ _ q15 q6
                have q18 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q18
                let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q19 (@Cash.Proof.ajs (Scale.R g) q8 q20 q21)
                have q23 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q22 q17
                let q26 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                have q27 := @Cash.Proof.cLeaf (Scale.R g) q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q27
                let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) q28 (@Cash.Proof.aj (Scale.R g) q8 q29 q30)
                let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                let q33 := Cash.Proof.node q29 q32
                have q34 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q8 q29 q32) (@Cash.Proof.aj (Scale.R g) q8 q33 q30)
                have q35 := Cash.Proof.normAdd _ _ _ _ _ q31 (@Cash.Proof.normAtom (Scale.R g) q8 a) q34
                have q36 := Cash.Proof.normSub _ _ _ _ _ q35 q19 (@Cash.Proof.left0 _ _ q33 q30 q21 _ _ (@Cash.Proof.left1 _ _ q29 q32 q21 _ _ (@Cash.Proof.aj _ _ q32 q21) (@Cash.Proof.aj _ _ q29 _)) (@Cash.Proof.aj _ _ _ q30))
                have q38 := fun (q25 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q25
                have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q19 (@Cash.Proof.azl (Scale.R g) q8 q21)
                have q42 := fun (q39 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q39
                have q43 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                have q45 := @Cash.Proof.aj (Scale.R g) q8 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi1) (@Cash.Proof.normAtom (Scale.R g) q8 b) q45
                have q47 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q48 := Cash.Proof.both _ _ _ _ _ _ _ q47 q27 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) (@Cash.Proof.normAtom (Scale.R g) q8 b) (@Cash.Proof.ajs _ _ _ _)) q48
                have q50 := Cash.Proof.right0 _ _ _ _ _ q47 (@Cash.Proof.azl (Scale.R g) q8 q30)
                have q51 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.aj (Scale.R g) q8 q29 q30)
                have q52 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q49 q51) (@Cash.Proof.normAtom (Scale.R g) q8 a) q34
                have q53 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q54 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q55 := Cash.Proof.both _ _ _ _ _ _ _ q53 q54 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q56 := @Cash.Proof.cLeaf (Scale.R g) q8 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (Cash.Proof.normNeg _ _ _ q52 q57) (@Cash.Proof.right1 _ _ _ _ q20 _ _ (@Cash.Proof.aj _ _ q20 _) (@Cash.Proof.aj _ _ _ _))
                have q59 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 q59
                have q61 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q29 _ q13 q32 q33 (@Cash.Proof.right1 _ _ q32 q21 q13 _ q32 q18 (@Cash.Proof.azr _ _ q32)) (@Cash.Proof.aj (Scale.R g) q8 q29 q32)) (@Cash.Proof.aj
                  (Scale.R g) q8 q14 q30) (@Cash.Proof.aj _ _ q33 _)
                have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                have q66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q65 (@Cash.Proof.azr (Scale.R g) q8 q20)
                have q67 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q2 0)
                have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q66 (And.left q67)
                have q71 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q13 q14)) => have q63 := (fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q29 (Cash.Proof.node q32 q21)) q30)) =>
                  have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 (Cash.Proof.hadd _ _ _ _ _ q24 q44 q61) (@Cash.Proof.both _ _ _ _ q33 _ _ _ _ (@Cash.Proof.both _ _ _ _ q29 q32 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                  (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.both _ _ q20 _ q14 q30 _ _ _ q10 q27 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl
                  (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :) :); have q70 := (fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => have q69 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q68
                  (@Cash.Proof.hadd _ _ _ _ _ q21 q14 q24 q64 (@Cash.Proof.left0 _ _ q13 q14 q21 _ q14 q18 (@Cash.Proof.azl _ _ q14))) q10 :); (Cash.Proof.hfalse q69 :) :); (Or.elim (Or.imp q38 q42 (And.right q43)) q63 q70 :)
                have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q65 (@Cash.Proof.azr (Scale.R g) q8 q13)
                have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (And.left q43)
                let q76 := max q2 0
                have q78 := fun (q75 : q76 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q14 _ q52 q11 (@Cash.Proof.left1 _ _ q33 q30 q14 _ _ (@Cash.Proof.ajs _ _ q30 q14)
                  (@Cash.Proof.aj _ _ q33 _))) q75
                have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q8) q11 (@Cash.Proof.azl (Scale.R g) q8 q14)
                have q82 := fun (q79 : q76 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q79
                have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (@Cash.Proof.normNeg _ _ q4 _ _ q35 q57) (@Cash.Proof.right0 _ _ _ _ q13 _ _ (@Cash.Proof.right1 _ _ _ _ q13 _ _ (@Cash.Proof.ajs _ _ q13 _)
                  (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                have q85 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q4 0)
                have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q84 q85
                have q87 := @Cash.Proof.aj (Scale.R g) q8 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
                have q88 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                have q90 := Cash.Proof.right1 _ _ _ _ _ q88 (@Cash.Proof.azr (Scale.R g) q8 q89)
                let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                let q92 := Cash.Proof.node q91 q89
                have q93 := @Cash.Proof.right1 (Scale.R g) _ q91 (Cash.Proof.node q89 q13) q21 q89 q92 q90 (@Cash.Proof.aj (Scale.R g) q8 q91 q89)
                have q94 := @Cash.Proof.aj (Scale.R g) q8 q92 (Cash.Proof.node q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26))
                have q99 := @Cash.Proof.cLeaf (Scale.R g) q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q100 := Cash.Proof.right1 _ _ _ _ _ q99 (@Cash.Proof.azr (Scale.R g) q8 q21)
                have q102 := fun (q72 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q21 q20)) => have q95 := (Cash.Proof.hadd _ _ _ _ _ q72 q86 (Cash.Proof.both _ _ _ _ _ _ _ q93 q87 q94) :); have q97 := (fun
                  (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q33 (Cash.Proof.node q14 q30))) => have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q95 (@Cash.Proof.both _ _ q33 _ q92 _ _ _ _ q55
                  (@Cash.Proof.both _ _ q14 q30 q20 _ _ _ _ (@Cash.Proof.cLeaf _ _ q9 _ _ rfl) q56 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :) :);
                  have q98 := (Or.resolve_left (Or.imp q78 q82 (And.right q67)) q97 :); have q101 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.hadd _ _ _ _ _ q98 q72 q100) q18 :); (Cash.Proof.hfalse q101 :)
                have q104 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q16 q23 (Cash.Proof.neCases _ _ _ q1)) q71 q102
                exact Classical.byContradiction q104)
theorem tail_eq (a : g.R) : X.tail Y a = (X.shift a ⊔ Y).d Y := rfl
@[simp] theorem tail_eq_zero (a : g.R) : X.tail Y a = 0 ↔ X.shift a ≤ Y := by simp [tail_eq]
set_option maxHeartbeats 4000000 in
theorem tail_sum (a : g.R) : X.tail Y a ^ 2 + Y.tail X (-a) ^ 2 = (X.shift a).d Y ^ 2 := by
  (suffices q0 : ∀ (x y : Scale.R g), max (x - y + a) 0 ^ 2 + max (y - x + -a) 0 ^ 2 = (x + a - y) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
      exact Joint.stat_eq _ (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.stat_tail g A V X Y _ X Y _ _ a (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _)) (@Joint.stat_tail g A V X Y _ Y X _ _ _
        (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _) (@Joint.rep_X g _ _ _ _ _ _ _ X Y _))) (Joint.stat_d _ (Joint.rep_shift _ a q1) q2) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro x y)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := x - y + a
   let q3 := max q2 0
   let q4 := y - x + -a
   let q5 := max q4 0
   let q6 := q3 ^ 2 + q5 ^ 2
   let q7 := (x + a - y) ^ 2
   have q9 := @Scale.instIsStrictOrderedRingR g
   let q10 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
   let q11 := Cash.Proof.pre y 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 y) q12
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ x a _ _ _ (@Cash.Proof.normAtom _ _ x) (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.aj _ _ _ _)) q13 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
     (@Cash.Proof.aj _ _ _ _))
   have q15 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   let q17 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q18 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q11)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj _ _ _ _)
   have q23 := Cash.Proof.mulR _ _ _ _ _ _ q16 q22 (@Cash.Proof.aj _ _ _ _)
   have q24 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q17)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@Cash.Proof.aj _ _ _ _)
   have q29 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q11)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
   have q33 := Cash.Proof.mulR _ _ _ _ _ _ q30 q32 (@Cash.Proof.ajs _ _ _ _)
   have q34 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   have q36 := Cash.Proof.preB y _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@Cash.Proof.aj _ _ _ _)
   let q39 := Cash.Proof.pre a 1 q11
   have q40 := @Cash.Proof.aLeaf (Scale.R g) q10 q39 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q41 := Cash.Proof.pre a 2 Cash.Proof.eps
   let q42 := Cash.Proof.pre y 2 Cash.Proof.eps
   have q43 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q40 q43 (@Cash.Proof.aj _ _ _ _)
   have q45 := Cash.Proof.mulR _ _ _ _ _ _ q28 (Cash.Proof.mulL _ _ _ _ _ _ q33 q38 q44) (@Cash.Proof.ajs _ _ _ _)
   let q46 := Cash.Proof.pre x 2 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   let q48 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
   let q49 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q39) q48
   let q50 := Cash.Proof.pre x 1 q17
   have q51 := @Cash.Proof.aLeaf (Scale.R g) q10 q50 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q52 := Cash.Proof.pre x 1 q11
   have q53 := @Cash.Proof.aLeaf (Scale.R g) q10 q52 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q51 q53 (@Cash.Proof.aj _ _ _ _)
   let q55 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 2, 0⟩ q52)
   have q56 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q47 q49) q55
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q47 q49) q54 q56
   have q58 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q10 _ _ q14) (Cash.Proof.mulL _ _ _ _ _ _ q23 q45 q57)
   have q59 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3)
   have q60 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5)
   have q63 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q10 Cash.Proof.eps)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
   let q65 := Cash.Proof.pre q3 2 Cash.Proof.eps
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q67 := Cash.Proof.pre q5 2 Cash.Proof.eps
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q59 q61) (Cash.Proof.powDouble _ _ _ _ q62 q64) (@Cash.Proof.ajs (Scale.R g) q10 q66 q68)
   have q70 := @Cash.Proof.cLeaf (Scale.R g) q10 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q10 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q70 q71 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q73 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q69 q72) (@Cash.Proof.left0 _ _ _ q55 _ _ _ (@Cash.Proof.both _ _ q47 q49 _ _ _ _ _ (@Cash.Proof.aj _ _ q47 _) (@Cash.Proof.ajs _ _ q49 _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ q55))
   have q74 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q7) => Cash.Proof.certify _ _ _ _ q73 q8
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q10 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := @Cash.Proof.cLeaf (Scale.R g) q10 q39 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf (Scale.R g) q10 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf (Scale.R g) q10 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q77 q80 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q76 q81 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q83 := @Cash.Proof.cLeaf (Scale.R g) q10 q50 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q84 := @Cash.Proof.cLeaf (Scale.R g) q10 q52 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q87 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q58 q86) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q68 q66 _ _ _ _ _ (@Cash.Proof.ajs _ _ q68 _) (@Cash.Proof.aj _ _ q66 _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _))
   have q88 := fun (q75 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q6) => Cash.Proof.certify _ _ _ _ q87 q75
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   let q91 := Cash.Proof.node q47 q90
   let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   let q93 := Cash.Proof.node q92 q49
   let q94 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf (Scale.R g) q10 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf (Scale.R g) q10 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf (Scale.R g) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   let q102 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q103 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q94)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
   let q105 := Cash.Proof.pre q3 1 q94
   let q106 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
   have q107 := @Cash.Proof.ajs (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q106
   have q108 := Cash.Proof.mulR _ _ _ _ _ _ q16 (Cash.Proof.mulR _ _ _ _ _ _ q104 q22 q107) (@Cash.Proof.aj _ _ q47 _)
   have q109 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q94)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q112 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q17)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   have q114 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q11)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   let q116 := Cash.Proof.pre q3 1 q17
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   let q118 := Cash.Proof.pre q3 1 q11
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q120 := Cash.Proof.mulR _ _ _ _ _ _ q113 q115 (@Cash.Proof.aj (Scale.R g) q10 q117 q119)
   let q121 := Cash.Proof.node q117 q119
   have q122 := Cash.Proof.mulR _ _ _ _ _ _ q111 q120 (@Cash.Proof.aj (Scale.R g) q10 q66 q121)
   have q123 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q17)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
   have q125 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q124 q126 (@Cash.Proof.aj (Scale.R g) q10 q117 q119)
   have q128 := Cash.Proof.mulR _ _ _ _ _ _ q127 (Cash.Proof.mulL _ _ _ _ _ _ q33 q38 q44) (@Cash.Proof.ajs (Scale.R g) q10 q121 q49)
   have q129 := @Cash.Proof.aLeaf (Scale.R g) q10 q116 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q130 := @Cash.Proof.aLeaf (Scale.R g) q10 q118 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q131 := Cash.Proof.leaf ⟨0, 2, 0⟩ q116
   let q132 := Cash.Proof.leaf ⟨2, 0, 0⟩ q118
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj (Scale.R g) q10 q131 q132)
   let q134 := Cash.Proof.node q66 q49
   let q135 := Cash.Proof.node q131 q132
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q66 q49) q133 (@Cash.Proof.aj (Scale.R g) q10 q134 q135)
   have q137 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q110 q28 q107) (Cash.Proof.mulL _ _ _ _ _ _ q122 q128 q136) (@Cash.Proof.ajs _ _ _ _)
   let q138 := Cash.Proof.node q134 q135
   have q139 := @Cash.Proof.aLeaf (Scale.R g) q10 q105 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q140 := Cash.Proof.leaf ⟨0, 2, 0⟩ q105
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q54 q139 (@Cash.Proof.aj (Scale.R g) q10 q55 q140)
   have q142 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q47 q138) (Cash.Proof.node q55 q140)
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q47 q138) q141 q142
   have q144 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q108 q137 q143)
   have q145 := Cash.Proof.right1 _ _ _ _ _ q70 (@Cash.Proof.azr (Scale.R g) q10 q47)
   have q146 := @Cash.Proof.right0 (Scale.R g) _ q91 q93 q68 q47 (Cash.Proof.node q47 q93) q145 (@Cash.Proof.aj (Scale.R g) q10 q47 q93)
   have q147 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q47 q93) q55
   have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normSub _ _ x y q101 _ _ (@Cash.Proof.normAtom _ _ x) q13 (@Cash.Proof.aj _ _ q101 _)) (@Cash.Proof.normAtom _ _ a)
     (@Cash.Proof.left1 _ _ q101 _ _ q102 _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q101 q102))) q99
   have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) q149 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q151 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
   have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q150 q151
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q157 := Cash.Proof.mulR _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj _ _ _ _)
   let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
   let q159 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52)
   have q160 := Cash.Proof.mulR _ _ _ _ _ _ q154 q157 (@Cash.Proof.ajs (Scale.R g) q10 q158 q159)
   let q161 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
   let q162 := Cash.Proof.node q159 q158
   have q163 := Cash.Proof.mulR _ _ _ _ _ _ q153 q160 (@Cash.Proof.aj (Scale.R g) q10 q161 q162)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
   let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q118
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj (Scale.R g) q10 q166 q167)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q171 := Cash.Proof.mulR _ _ _ _ _ _ q169 q170 (@Cash.Proof.ajs _ _ _ _)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
   have q174 := Cash.Proof.mulR _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj _ _ _ _)
   have q175 := @Cash.Proof.aLeaf (Scale.R g) q10 q39 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q176 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
   have q177 := Cash.Proof.both _ _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj _ _ _ _)
   let q178 := Cash.Proof.node q166 q167
   let q179 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
   let q180 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q39) q179
   have q181 := Cash.Proof.mulR _ _ _ _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q171 q174 q177) (@Cash.Proof.ajs (Scale.R g) q10 q178 q180)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q184 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj _ _ _ _)
   let q185 := Cash.Proof.node q180 q178
   have q186 := Cash.Proof.mulR _ _ _ _ _ _ q184 q181 (@Cash.Proof.ajs (Scale.R g) q10 q159 q185)
   have q187 := @Cash.Proof.aLeaf (Scale.R g) q10 q50 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q188 := @Cash.Proof.aLeaf (Scale.R g) q10 q52 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q189 := Cash.Proof.both _ _ _ _ _ _ _ q187 q188 (@Cash.Proof.aj _ _ _ _)
   let q190 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q50) (Cash.Proof.leaf ⟨2, 0, 0⟩ q52)
   have q191 := Cash.Proof.left0 _ _ _ _ _ q189 (@Cash.Proof.aj (Scale.R g) q10 q190 q158)
   have q192 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q161 q185) (Cash.Proof.node q190 q158)
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q161 q185) q191 q192
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q46) rfl
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q41) rfl
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
   have q199 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ q41) (Cash.Proof.leaf ⟨0, 2, 0⟩ q42)
   let q200 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q41) (Cash.Proof.leaf ⟨0, 2, 0⟩ q42)
   have q201 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨4, 0, 0⟩ q39) q200
   have q202 := Cash.Proof.mulL _ _ _ _ _ _ q196 (Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q199) q201
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q116) (@Eq.refl Bool true)
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q118) (@Eq.refl Bool true)
   let q205 := Cash.Proof.leaf ⟨2, 0, 0⟩ q116
   let q206 := Cash.Proof.leaf ⟨0, 2, 0⟩ q118
   have q207 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj (Scale.R g) q10 q205 q206)
   let q208 := Cash.Proof.node q205 q206
   have q209 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q39) q200) q208
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q195 (Cash.Proof.mulL _ _ _ _ _ _ q202 q207 q209) (@Cash.Proof.aj _ _ _ _)
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q105) (@Eq.refl Bool true)
   have q212 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q50) rfl
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q52) rfl
   have q214 := Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj _ _ _ _)
   let q215 := Cash.Proof.leaf ⟨2, 0, 0⟩ q105
   have q216 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q50) (Cash.Proof.leaf ⟨4, 0, 0⟩ q52)) q215
   have q217 := Cash.Proof.mulL _ _ _ _ _ _ q210 (Cash.Proof.mulL _ _ _ _ _ _ q214 q211 q216) (@Cash.Proof.aj _ _ _ _)
   have q219 := @Cash.Proof.aLeaf (Scale.R g) q10 q46 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q220 := @Cash.Proof.aLeaf (Scale.R g) q10 q39 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q221 := @Cash.Proof.aLeaf (Scale.R g) q10 q41 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.aLeaf (Scale.R g) q10 q42 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q39) q179
   have q224 := Cash.Proof.both _ _ _ _ _ _ _ q220 (Cash.Proof.both _ _ _ _ _ _ _ q221 q222 q176) q223
   have q225 := Cash.Proof.left1 _ _ _ _ _ q224 (@Cash.Proof.aj (Scale.R g) q10 q92 q180)
   let q226 := Cash.Proof.node q92 q180
   have q227 := Cash.Proof.right0 _ _ _ _ _ q225 (@Cash.Proof.aj (Scale.R g) q10 q226 q208)
   have q228 := Cash.Proof.both _ _ _ _ _ _ _ q219 q227 (@Cash.Proof.aj _ _ q161 _)
   have q229 := @Cash.Proof.aLeaf (Scale.R g) q10 q50 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
   have q230 := @Cash.Proof.aLeaf (Scale.R g) q10 q52 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q231 := Cash.Proof.both _ _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj _ _ _ _)
   have q232 := Cash.Proof.right0 _ _ _ _ _ q231 (@Cash.Proof.aj (Scale.R g) q10 q190 q215)
   have q233 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q161 (Cash.Proof.node q226 q208)) (Cash.Proof.node q190 q215)
   have q235 := Cash.Proof.both _ _ _ _ _ _ _ q71 q81 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q236 := @Cash.Proof.cLeaf (Scale.R g) q10 q116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q237 := @Cash.Proof.cLeaf (Scale.R g) q10 q118 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q238 := @Cash.Proof.both (Scale.R g) _ q131 q132 q205 q206 Cash.Proof.z Cash.Proof.z Cash.Proof.z q236 q237 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q239 := @Cash.Proof.both (Scale.R g) _ q134 q135 q226 q208 Cash.Proof.z Cash.Proof.z Cash.Proof.z q235 q238 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q240 := @Cash.Proof.both (Scale.R g) _ q47 q138 q161 (Cash.Proof.node q226 q208) Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q239 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q241 := @Cash.Proof.cLeaf (Scale.R g) q10 q105 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q242 := @Cash.Proof.both (Scale.R g) _ q55 q140 q190 q215 Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q241 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q243 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q47 q138) (Cash.Proof.node q55 q140) (Cash.Proof.node q161 (Cash.Proof.node q226 q208)) (Cash.Proof.node q190 q215) Cash.Proof.z Cash.Proof.z Cash.Proof.z q240 q242
     (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q247 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 a) q96
   have q248 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ y x _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 y) (@Cash.Proof.normNeg _ _ x q101 _ (@Cash.Proof.normAtom _ _ x) q95) (@Cash.Proof.ajs _ _ _ _)) q247
     (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q249 := @Cash.Proof.cLeaf (Scale.R g) q10 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q250 := @Cash.Proof.cLeaf (Scale.R g) q10 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q251 := Cash.Proof.both _ _ _ _ _ _ _ q250 q12 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q252 := Cash.Proof.both _ _ _ _ _ _ _ q249 q251 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q253 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) (Cash.Proof.normNeg _ _ _ q248 q252) (@Cash.Proof.right0 _ _ q101 q102 _ _ _ (@Cash.Proof.ajs _ _ _ q101) (@Cash.Proof.aj _ _ _ q102))
   have q254 := And.left (@Cash.Rules.max_rule (Scale.R g) q10 q4 0)
   have q255 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q253 q254
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q257 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q94)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q257 rfl
   let q259 := Cash.Proof.pre q5 1 q94
   let q260 := Cash.Proof.leaf ⟨0, 1, 0⟩ q259
   have q261 := Cash.Proof.mulR _ _ _ _ _ _ q256 q258 (@Cash.Proof.aj (Scale.R g) q10 q161 q260)
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q264 := Cash.Proof.mulR _ _ _ _ _ _ q262 q263 (@Cash.Proof.aj _ _ _ _)
   have q265 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q161 q260) q159
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q268 := Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@Cash.Proof.aj _ _ _ _)
   have q269 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q17)
   have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q269 rfl
   have q271 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q10 q11)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   let q273 := Cash.Proof.pre q5 1 q17
   let q274 := Cash.Proof.leaf ⟨0, 1, 0⟩ q273
   let q275 := Cash.Proof.pre q5 1 q11
   let q276 := Cash.Proof.leaf ⟨1, 0, 0⟩ q275
   have q277 := Cash.Proof.mulL _ _ _ _ _ _ q270 q272 (@Cash.Proof.ajs (Scale.R g) q10 q274 q276)
   let q278 := Cash.Proof.node q276 q274
   have q279 := Cash.Proof.mulR _ _ _ _ _ _ q268 q277 (@Cash.Proof.ajs (Scale.R g) q10 q159 q278)
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q282 := Cash.Proof.mulR _ _ _ _ _ _ q280 q281 (@Cash.Proof.ajs _ _ _ _)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
   have q285 := Cash.Proof.mulR _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj _ _ _ _)
   have q286 := @Cash.Proof.ajs (Scale.R g) q10 (Cash.Proof.node q278 q159) q180
   have q287 := Cash.Proof.mulR _ _ _ _ _ _ q279 (Cash.Proof.mulL _ _ _ _ _ _ q282 q285 q177) q286
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q261 q264 q265) q287 (@Cash.Proof.both _ _ _ q159 q180 _ _ _ _ (@Cash.Proof.left1 _ _ q161 q260 q180 _ _ (@Cash.Proof.aj _ _ q260 q180) (@Cash.Proof.aj _ _ q161 _))
     (@Cash.Proof.right1 _ _ q278 q159 q159 q190 _ q189 (@Cash.Proof.aj _ _ q278 q190)) (@Cash.Proof.aj _ _ _ _))
   have q289 := @Cash.Proof.cLeaf (Scale.R g) q10 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q290 := @Cash.Proof.left0 (Scale.R g) _ q92 q49 q66 Cash.Proof.z q49 q289 (@Cash.Proof.azl (Scale.R g) q10 q49)
   have q291 := @Cash.Proof.left1 (Scale.R g) _ q91 q93 q66 q49 (Cash.Proof.node q91 q49) q290 (@Cash.Proof.aj (Scale.R g) q10 q91 q49)
   have q292 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q91 q49) q55
   have q294 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q4 0)
   have q295 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
     (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q294)
   have q296 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q94)
   have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q296 rfl
   let q298 := Cash.Proof.leaf ⟨1, 0, 0⟩ q259
   have q299 := Cash.Proof.mulR _ _ _ _ _ _ q297 q64 (@Cash.Proof.ajs (Scale.R g) q10 q298 q68)
   have q300 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q17)
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q300 rfl
   have q302 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q10 q11)
   have q303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q302 rfl
   let q304 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
   let q305 := Cash.Proof.leaf ⟨0, 1, 0⟩ q275
   have q306 := Cash.Proof.mulR _ _ _ _ _ _ q301 q303 (@Cash.Proof.ajs (Scale.R g) q10 q304 q305)
   let q307 := Cash.Proof.node q305 q304
   have q308 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q68 q298) q307
   have q309 := Cash.Proof.hmul _ _ _ _ _ q295 q255 (Cash.Proof.mulR _ _ _ _ _ _ q299 q306 q308)
   have q310 := @Cash.Proof.cLeaf (Scale.R g) q10 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q311 := Cash.Proof.left1 _ _ _ _ _ q310 (@Cash.Proof.azr (Scale.R g) q10 q47)
   let q312 := Cash.Proof.node q298 q49
   have q313 := Cash.Proof.both _ _ _ _ _ _ _ q311 (@Cash.Proof.ajs (Scale.R g) q10 q49 q298) (@Cash.Proof.aj (Scale.R g) q10 q47 q312)
   have q314 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q47 q312) (Cash.Proof.node q307 q55)
   have q315 := Cash.Proof.both _ _ _ _ _ _ _ q313 (@Cash.Proof.ajs (Scale.R g) q10 q55 q307) q314
   have q317 := @Cash.Proof.cLeaf (Scale.R g) q10 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q318 := @Cash.Proof.cLeaf (Scale.R g) q10 q259 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q319 := @Cash.Proof.cLeaf (Scale.R g) q10 q39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q320 := @Cash.Proof.cLeaf (Scale.R g) q10 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q321 := @Cash.Proof.cLeaf (Scale.R g) q10 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q322 := Cash.Proof.both _ _ _ _ _ _ _ q320 q321 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q323 := Cash.Proof.both _ _ _ _ _ _ _ q319 q322 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q324 := Cash.Proof.both _ _ _ _ _ _ _ q318 q323 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q325 := Cash.Proof.both _ _ _ _ _ _ _ q317 q324 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q326 := @Cash.Proof.cLeaf (Scale.R g) q10 q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q327 := @Cash.Proof.cLeaf (Scale.R g) q10 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q328 := @Cash.Proof.both (Scale.R g) _ q276 q274 q305 q304 Cash.Proof.z Cash.Proof.z Cash.Proof.z q326 q327 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q329 := @Cash.Proof.cLeaf (Scale.R g) q10 q50 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q330 := @Cash.Proof.cLeaf (Scale.R g) q10 q52 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q331 := Cash.Proof.both _ _ _ _ _ _ _ q329 q330 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q332 := Cash.Proof.both _ _ _ _ _ _ _ q328 q331 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q333 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q161 (Cash.Proof.node q260 q180)) (Cash.Proof.node q278 q190) (Cash.Proof.node q47 q312) (Cash.Proof.node q307 q55) Cash.Proof.z Cash.Proof.z Cash.Proof.z q325 q332
     (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q337 := fun (q89 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node q91 q93) q55)) => have q148 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hsq _ _ _ q68 q64) q89 (Cash.Proof.right0 _ _ _ _ _ q146 q147) :);
     have q245 := (fun (q100 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node q101 q102)) => have q194 := (Cash.Proof.hmul _ _ _ _ _ q100 q152 (Cash.Proof.mulL _ _ _ _ _ _ q163 q186 q193) :);
     have q218 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q194 (@Cash.Proof.hpos (Scale.R g) q10 (⟨2, 0, 0⟩) rfl) q217 :); have q234 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q148 q218
     (Cash.Proof.both _ _ _ _ _ _ _ q228 q232 q233) :); have q244 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q144 q234 q243 :); (Cash.Proof.hfalse q244 :) :); have q293 := (Cash.Proof.hadd _ _ _ _ _ q89 (@Cash.Proof.hsq _ _ _ q66 q61)
     (Cash.Proof.left0 _ _ _ _ _ q291 q292) :); have q316 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q293 q309 q315 :); have q335 := (fun (q246 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q94) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)))) => have q334 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q246 q255 q288) q316 q333 :);
     (Cash.Proof.hfalse q334 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q99) q245 q335 :)
   let q340 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q341 := Cash.Proof.leaf ⟨0, 1, 0⟩ q340
   let q343 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q344 := Cash.Proof.leaf ⟨0, 1, 0⟩ q343
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q67) rfl
   have q347 := And.right (@Cash.Rules.max_rule (Scale.R g) q10 q2 0)
   have q348 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
     (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q347)
   have q349 := @Cash.Proof.cLeaf (Scale.R g) q10 q343 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q65) rfl
   have q353 := Cash.Proof.left1 _ _ _ _ _ q70 (@Cash.Proof.azr (Scale.R g) q10 q161)
   have q354 := @Cash.Proof.left0 (Scale.R g) _ q66 q180 q92 Cash.Proof.z q180 q71 (@Cash.Proof.azl (Scale.R g) q10 q180)
   have q355 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q161 q68) (Cash.Proof.node q66 q180) q90 q92 q161 q180 (Cash.Proof.node q161 q180) q353 q354 (@Cash.Proof.aj (Scale.R g) q10 q161 q180)
   have q356 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q161 q180) q190
   have q362 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ a _ _ _ (@Cash.Proof.normSub _ _ x y q101 _ _ (@Cash.Proof.normAtom _ _ x) q13 (@Cash.Proof.aj _ _ q101 _)) (@Cash.Proof.normAtom (Scale.R g) q10 a)
     (@Cash.Proof.left1 _ _ q101 _ _ q102 _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q101 q102))) (@Cash.Proof.normNeg _ _ q3 _ q344 (@Cash.Proof.normAtom (Scale.R g) q10 q3) q349) (@Cash.Proof.left1 _ _ q101 q102 q344 _ _
     (@Cash.Proof.ajs _ _ q102 q344) (@Cash.Proof.aj _ _ q101 _))
   have q364 := fun (q361 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q362 q361
   have q366 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) (@Cash.Proof.normNeg _ _ q3 _ q344 (@Cash.Proof.normAtom (Scale.R g) q10 q3) q349) (@Cash.Proof.azl (Scale.R g) q10 q344)
   have q368 := fun (q365 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q366 q365
   have q373 := Cash.Proof.mulL _ _ _ _ _ _ q23 (@Cash.Proof.mulR _ _ q101 q102 _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q110 q28 q107) (@Cash.Proof.mulL _ _ q344 q102 q102 q121 q49 _ q120 (Cash.Proof.mulL _ _ _ _ _ _ q33 q38 q44)
     (@Cash.Proof.ajs (Scale.R g) q10 q121 q49)) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.both _ _ q47 q106 _ _ _ _ _ (@Cash.Proof.aj _ _ q47 _) (@Cash.Proof.right0 _ _ q106 _ q106 q55 _ q54 (@Cash.Proof.aj _ _ q55 _))
     (@Cash.Proof.aj _ _ _ _))
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q65) rfl
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
   have q376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q41) rfl
   have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
   have q378 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) (Cash.Proof.leaf ⟨0, 1, 1⟩ q42)
   let q379 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) (Cash.Proof.leaf ⟨0, 1, 1⟩ q42)
   have q380 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q379
   have q381 := Cash.Proof.mulL _ _ _ _ _ _ q375 (Cash.Proof.mulL _ _ _ _ _ _ q376 q377 q378) q380
   let q382 := Cash.Proof.leaf ⟨1, 0, 1⟩ q65
   let q383 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q379
   have q384 := Cash.Proof.mulL _ _ _ _ _ _ q374 q381 (@Cash.Proof.aj (Scale.R g) q10 q382 q383)
   have q385 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q46) rfl
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q67) rfl
   have q387 := Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@Cash.Proof.aj _ _ _ _)
   let q388 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q46) (Cash.Proof.leaf ⟨1, 0, 1⟩ q67)
   let q389 := Cash.Proof.node q382 q383
   have q390 := Cash.Proof.mulL _ _ _ _ _ _ q387 q384 (@Cash.Proof.aj (Scale.R g) q10 q388 q389)
   have q391 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q50) rfl
   have q392 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q52) rfl
   have q393 := Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@Cash.Proof.aj _ _ _ _)
   have q394 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q388 q389) q159
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q46) rfl
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q65) rfl
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
   have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q41) rfl
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
   have q401 := @Cash.Proof.mulL (Scale.R g) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q39) q48 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q379 q383 q398 (Cash.Proof.mulL _ _ _ _ _ _ q399 q400 q378) q380
   let q402 := Cash.Proof.leaf ⟨0, 1, 1⟩ q65
   have q403 := Cash.Proof.mulL _ _ _ _ _ _ q397 q401 (@Cash.Proof.aj (Scale.R g) q10 q402 q383)
   have q404 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q116) rfl
   have q405 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q118) rfl
   have q406 := @Cash.Proof.mulL (Scale.R g) _ q131 q132 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q166 q167 q178 q404 q405 (@Cash.Proof.aj (Scale.R g) q10 q166 q167)
   let q407 := Cash.Proof.node q402 q383
   have q408 := Cash.Proof.mulL _ _ _ _ _ _ q403 q406 (@Cash.Proof.aj (Scale.R g) q10 q407 q178)
   have q409 := Cash.Proof.mulL _ _ _ _ _ _ q396 q408 (@Cash.Proof.aj _ _ _ _)
   have q410 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q105) rfl
   have q411 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q50) rfl
   have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q52) rfl
   have q413 := Cash.Proof.mulL _ _ _ _ _ _ q411 q412 (@Cash.Proof.aj _ _ _ _)
   have q414 := Cash.Proof.mulL _ _ _ _ _ _ q413 q410 (@Cash.Proof.aj (Scale.R g) q10 q159 q158)
   have q415 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q46) (Cash.Proof.node q407 q178)) q162
   have q417 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q10 q67) rfl
   have q420 := @Cash.Proof.cLeaf (Scale.R g) q10 q65 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q421 := @Cash.Proof.aLeaf (Scale.R g) q10 q41 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q422 := @Cash.Proof.aLeaf (Scale.R g) q10 q42 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q423 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q379 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q379 (Cash.Proof.leaf ⟨2, 0, 0⟩ q39) q179 q180 q175 (Cash.Proof.both _ _ _ _ _ _ _ q421 q422 q176) q223
   have q424 := Cash.Proof.both _ _ _ _ _ _ _ q420 q423 (@Cash.Proof.azl (Scale.R g) q10 q180)
   have q425 := @Cash.Proof.right0 (Scale.R g) _ q407 q178 q389 q180 q185 q424 (@Cash.Proof.aj (Scale.R g) q10 q180 q178)
   have q426 := @Cash.Proof.aLeaf (Scale.R g) q10 q46 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q427 := @Cash.Proof.cLeaf (Scale.R g) q10 q67 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q428 := Cash.Proof.both _ _ _ _ _ _ _ q426 q427 (@Cash.Proof.azr (Scale.R g) q10 q161)
   have q429 := Cash.Proof.both _ _ _ _ _ _ _ q428 q425 (@Cash.Proof.aj (Scale.R g) q10 q161 q185)
   have q430 := Cash.Proof.both _ _ _ _ _ _ _ q429 (@Cash.Proof.right0 _ _ q159 q158 q159 q190 _ q189 (@Cash.Proof.aj (Scale.R g) q10 q190 q158)) q192
   have q432 := @Cash.Proof.cLeaf (Scale.R g) q10 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q433 := @Cash.Proof.cLeaf (Scale.R g) q10 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q434 := @Cash.Proof.both (Scale.R g) _ q117 q119 q166 q167 Cash.Proof.z Cash.Proof.z Cash.Proof.z q432 q433 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q435 := @Cash.Proof.both (Scale.R g) _ q49 q121 q180 q178 Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q434 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q436 := @Cash.Proof.both (Scale.R g) _ q47 (Cash.Proof.node q49 q121) q161 q185 Cash.Proof.z Cash.Proof.z Cash.Proof.z q76 q435 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q437 := @Cash.Proof.cLeaf (Scale.R g) q10 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q438 := @Cash.Proof.both (Scale.R g) _ q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q190 q158 Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q437 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q439 := Cash.Proof.both _ _ _ _ _ _ _ q436 q438 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q442 := @Cash.Proof.cLeaf (Scale.R g) q10 q343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q446 := Cash.Proof.leaf ⟨1, 0, 0⟩ q340
   have q450 := fun (q448 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q4 q5 _ q341 _ q248 (@Cash.Proof.normNeg _ _ q5 q446 q341 (@Cash.Proof.normAtom (Scale.R g) q10 q5)
     (@Cash.Proof.cLeaf _ _ q340 _ _ (@Eq.refl Bool true))) (@Cash.Proof.left0 _ _ _ _ q341 _ _ (@Cash.Proof.aj _ _ _ q341) (@Cash.Proof.aj _ _ _ _))) q448
   have q452 := @Cash.Proof.cLeaf (Scale.R g) q10 q340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q453 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q10 q5) q452
   have q454 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q10) q453 (@Cash.Proof.azl (Scale.R g) q10 q341)
   have q456 := fun (q451 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q454 q451
   have q458 := @Cash.Proof.cLeaf (Scale.R g) q10 q340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q343) rfl
   have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q17) rfl
   have q470 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q11) rfl
   have q471 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q94) rfl
   have q473 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q340) rfl
   have q474 := Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@Cash.Proof.aj (Scale.R g) q10 q101 q446)
   have q475 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q101 q446) q102
   have q476 := Cash.Proof.mulL _ _ _ _ _ _ q474 (Cash.Proof.mulL _ _ _ _ _ _ q469 q470 q471) q475
   have q477 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q101 q102 _ _ _ _ (@Cash.Proof.mulL _ _ q101 q446 q101 q47 q298 _ q16 q297 (@Cash.Proof.aj _ _ q47 q298)) (@Cash.Proof.mulL _ _ q101 q446 q102 q106 q307 _ q22 q306
     (@Cash.Proof.ajs _ _ q106 q307)) (@Cash.Proof.aj _ _ _ _)) q45 (@Cash.Proof.both _ _ _ _ q49 q106 _ _ _ (@Cash.Proof.left1 _ _ q47 q298 q49 q312 _ (@Cash.Proof.aj _ _ q298 q49) (@Cash.Proof.aj (Scale.R g) q10 q47 q312))
     (@Cash.Proof.left1 _ _ q307 q106 q106 q55 _ q54 (@Cash.Proof.aj _ _ q307 q55)) q314)
   have q479 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q46) rfl
   have q480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q259) (@Eq.refl Bool true)
   have q481 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
   have q482 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q41) rfl
   have q483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
   have q484 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41) (Cash.Proof.leaf ⟨2, 0, 0⟩ q42)
   let q485 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q41) (Cash.Proof.leaf ⟨2, 0, 0⟩ q42)
   have q486 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 4, 0⟩ q39) q485
   have q487 := Cash.Proof.mulL _ _ _ _ _ _ q481 (Cash.Proof.mulL _ _ _ _ _ _ q482 q483 q484) q486
   let q488 := Cash.Proof.leaf ⟨2, 0, 0⟩ q259
   have q489 := @Cash.Proof.aj (Scale.R g) q10 q488 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q39) q485)
   have q490 := Cash.Proof.mulL _ _ _ _ _ _ q479 (Cash.Proof.mulL _ _ _ _ _ _ q480 q487 q489) (@Cash.Proof.aj _ _ _ _)
   have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q275) (@Eq.refl Bool true)
   have q492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q273) (@Eq.refl Bool true)
   let q493 := Cash.Proof.leaf ⟨0, 2, 0⟩ q275
   let q494 := Cash.Proof.leaf ⟨2, 0, 0⟩ q273
   have q495 := Cash.Proof.mulL _ _ _ _ _ _ q491 q492 (@Cash.Proof.aj (Scale.R g) q10 q493 q494)
   have q496 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q50) rfl
   have q497 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q52) rfl
   have q498 := Cash.Proof.mulL _ _ _ _ _ _ q496 q497 (@Cash.Proof.aj _ _ _ _)
   let q499 := Cash.Proof.node q493 q494
   have q500 := @Cash.Proof.aj (Scale.R g) q10 q499 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 4, 0⟩ q52))
   have q501 := Cash.Proof.mulL _ _ _ _ _ _ q490 (Cash.Proof.mulL _ _ _ _ _ _ q495 q498 q500) (@Cash.Proof.aj _ _ _ _)
   have q502 := @Cash.Proof.aLeaf (Scale.R g) q10 q39 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q503 := @Cash.Proof.aLeaf (Scale.R g) q10 q41 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q504 := @Cash.Proof.aLeaf (Scale.R g) q10 q42 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q505 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ q39) q48
   have q506 := Cash.Proof.both _ _ _ _ _ _ _ q502 (Cash.Proof.both _ _ _ _ _ _ _ q503 q504 q43) q505
   have q507 := Cash.Proof.right1 _ _ _ _ _ q506 (@Cash.Proof.aj (Scale.R g) q10 q66 q49)
   let q508 := Cash.Proof.node q488 q134
   have q509 := @Cash.Proof.left1 (Scale.R g) _ q488 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q39) q485) (Cash.Proof.node q66 q180) q134 q508 q507 (@Cash.Proof.aj (Scale.R g) q10 q488 q134)
   have q510 := @Cash.Proof.aLeaf (Scale.R g) q10 q46 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q511 := Cash.Proof.node q47 q68
   have q512 := @Cash.Proof.right0 (Scale.R g) _ q161 q68 (Cash.Proof.leaf ⟨2, 0, 0⟩ q46) q47 q511 q510 (@Cash.Proof.aj (Scale.R g) q10 q47 q68)
   have q513 := Cash.Proof.both _ _ _ _ _ _ _ q512 q509 (@Cash.Proof.aj (Scale.R g) q10 q511 q508)
   have q514 := @Cash.Proof.aLeaf (Scale.R g) q10 q50 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q515 := @Cash.Proof.aLeaf (Scale.R g) q10 q52 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q516 := Cash.Proof.both _ _ _ _ _ _ _ q514 q515 (@Cash.Proof.aj _ _ _ _)
   have q517 := Cash.Proof.left1 _ _ _ _ _ q516 (@Cash.Proof.aj (Scale.R g) q10 q499 q55)
   let q518 := Cash.Proof.node q499 q55
   have q519 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q511 q508) q518
   have q521 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
   have q522 := @Cash.Proof.mulR (Scale.R g) _ q101 q446 q101 q47 q298 (Cash.Proof.node q47 q298) q16 q521 (@Cash.Proof.aj (Scale.R g) q10 q47 q298)
   have q523 := @Cash.Proof.aLeaf (Scale.R g) q10 q259 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q524 := @Cash.Proof.both (Scale.R g) _ q47 q298 q68 q298 q511 q488 (Cash.Proof.node q511 q488) (@Cash.Proof.aj (Scale.R g) q10 q47 q68) q523 (@Cash.Proof.aj (Scale.R g) q10 q511 q488)
   have q525 := Cash.Proof.mulL _ _ _ _ _ _ q22 q306 (@Cash.Proof.ajs (Scale.R g) q10 q106 q307)
   let q526 := Cash.Proof.node q307 q106
   have q527 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q511 q488) q526
   have q528 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q522 q299 q524) q525 q527
   have q529 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q269 rfl
   have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q271 rfl
   have q531 := @Cash.Proof.mulL (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q446 q304 q305 q307 q529 q530 (@Cash.Proof.ajs (Scale.R g) q10 q304 q305)
   have q532 := @Cash.Proof.mulR (Scale.R g) _ q101 q446 q102 q106 q307 q526 q28 q531 (@Cash.Proof.ajs (Scale.R g) q10 q106 q307)
   have q533 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.node q101 q446) q102 q102 q526 q49 (Cash.Proof.node q49 q526) q532 (Cash.Proof.mulL _ _ _ _ _ _ q33 q38 q44) (@Cash.Proof.ajs (Scale.R g) q10 q526 q49)
   have q534 := @Cash.Proof.aLeaf (Scale.R g) q10 q275 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q535 := @Cash.Proof.aLeaf (Scale.R g) q10 q273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q536 := @Cash.Proof.both (Scale.R g) _ q305 q304 q305 q304 q493 q494 q499 q534 q535 (@Cash.Proof.aj (Scale.R g) q10 q493 q494)
   have q537 := @Cash.Proof.both (Scale.R g) _ q307 q106 q307 q106 q499 q55 q518 q536 q54 (@Cash.Proof.aj (Scale.R g) q10 q499 q55)
   let q538 := Cash.Proof.node q488 q49
   have q539 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q10 q488 q49) (@Cash.Proof.aj (Scale.R g) q10 q511 q538)
   have q540 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q511 q538) q518
   have q541 := Cash.Proof.mulL _ _ _ _ _ _ q528 q533 (Cash.Proof.both _ _ _ _ _ _ _ q539 q537 q540)
   have q543 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q259) rfl
   have q544 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q39) rfl
   have q545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q41) rfl
   have q546 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q42) rfl
   have q547 := @Cash.Proof.mulL (Scale.R g) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q39) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q39) q179 q180 q544 (Cash.Proof.mulL _ _ _ _ _ _ q545 q546 q176) q223
   let q548 := Cash.Proof.leaf ⟨0, 2, 0⟩ q259
   have q549 := Cash.Proof.mulL _ _ _ _ _ _ q543 q547 (@Cash.Proof.aj (Scale.R g) q10 q548 q180)
   have q550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q46) rfl
   have q551 := Cash.Proof.mulL _ _ _ _ _ _ q550 q345 (@Cash.Proof.aj (Scale.R g) q10 q161 q90)
   let q552 := Cash.Proof.node q161 q90
   let q553 := Cash.Proof.node q548 q180
   have q554 := Cash.Proof.mulL _ _ _ _ _ _ q551 q549 (@Cash.Proof.aj (Scale.R g) q10 q552 q553)
   have q555 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q275) rfl
   have q556 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q273) rfl
   let q557 := Cash.Proof.leaf ⟨2, 0, 0⟩ q275
   let q558 := Cash.Proof.leaf ⟨0, 2, 0⟩ q273
   have q559 := Cash.Proof.mulL _ _ _ _ _ _ q555 q556 (@Cash.Proof.aj (Scale.R g) q10 q557 q558)
   have q560 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q50) rfl
   have q561 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q10 q52) rfl
   have q562 := Cash.Proof.mulL _ _ _ _ _ _ q560 q561 (@Cash.Proof.aj _ _ _ _)
   let q563 := Cash.Proof.node q557 q558
   have q564 := Cash.Proof.mulL _ _ _ _ _ _ q559 q562 (@Cash.Proof.aj (Scale.R g) q10 q563 q190)
   have q565 := @Cash.Proof.aj (Scale.R g) q10 (Cash.Proof.node q552 q553) (Cash.Proof.node q563 q190)
   have q567 := Cash.Proof.both _ _ _ _ _ _ _ q76 q70 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q568 := @Cash.Proof.cLeaf (Scale.R g) q10 q259 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q569 := @Cash.Proof.left1 (Scale.R g) _ q66 q49 q180 Cash.Proof.z q66 q81 (@Cash.Proof.azr (Scale.R g) q10 q66)
   have q570 := @Cash.Proof.both (Scale.R g) _ q488 q134 q548 q180 Cash.Proof.z q66 q66 q568 q569 (@Cash.Proof.azl (Scale.R g) q10 q66)
   have q571 := @Cash.Proof.both (Scale.R g) _ q511 q508 q552 q553 Cash.Proof.z q66 q66 q567 q570 (@Cash.Proof.azl (Scale.R g) q10 q66)
   have q572 := @Cash.Proof.cLeaf (Scale.R g) q10 q275 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q573 := @Cash.Proof.cLeaf (Scale.R g) q10 q273 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q574 := @Cash.Proof.both (Scale.R g) _ q493 q494 q557 q558 Cash.Proof.z Cash.Proof.z Cash.Proof.z q572 q573 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q575 := @Cash.Proof.both (Scale.R g) _ q499 q55 q563 q190 Cash.Proof.z Cash.Proof.z Cash.Proof.z q574 q85 (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)
   have q576 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q511 q508) q518 (Cash.Proof.node q552 q553) (Cash.Proof.node q563 q190) q66 Cash.Proof.z q66 q571 q575 (@Cash.Proof.azr (Scale.R g) q10 q66)
   have q581 := fun (q338 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q161 q68) (Cash.Proof.node q66 q180)) q190)) => have q395 := (Cash.Proof.hmul _ _ _ _ _ q338 (@Cash.Proof.hpos
     (Scale.R g) q10 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q390 q393 q394) :); have q444 := (fun (q339 : Cash.Proof.Holds Cash.Proof.Kind.ge q341) => have q346 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ q68
     (@Cash.Proof.heq _ _ _ q341 q295 q339 (@Cash.Proof.cLeaf _ _ q340 _ _ (@Eq.refl Bool true))) q64) q345 :); have q359 := (fun (q342 : Cash.Proof.Holds Cash.Proof.Kind.ge q344) => have q350 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heq _ _ q348 q342 q349) q61 :); have q352 := (Cash.Proof.hadd _ _ _ _ _ q346 (Cash.Proof.heqMul _ _ _ q350 q351) (@Cash.Proof.aj (Scale.R g) q10 q90 q92) :);
     have q357 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q338 q352 (Cash.Proof.left0 _ _ _ _ _ q355 q356) :); have q358 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hsq _ _ _ _
     (Cash.Proof.mulL _ _ _ _ _ _ q23 q45 q57)) q357 q86 :); (Cash.Proof.hfalse q358 :) :); have q418 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ q68 (@Cash.Proof.heq _ _ _ q341 q295 q339 (@Cash.Proof.cLeaf _ _ q340 _ _
     (@Eq.refl Bool true))) q64) q417 :); have q441 := (fun (q360 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q343)) => have q371 := (fun (q369 : Cash.Proof.Holds Cash.Proof.Kind.eq q344) => Cash.Proof.hfalse
     (@Cash.Proof.hadd _ _ _ _ q344 _ _ q369 q360 (@Cash.Proof.cLeaf _ _ q343 _ _ (@Eq.refl Bool true))) :); have q372 := (Or.resolve_right (Or.imp q364 q368 (And.right q347)) q371 :); have q416 := (Cash.Proof.heqMul _ _ _
     (@Cash.Proof.heqMul _ _ _ _ _ q372 (Cash.Proof.mulL _ _ _ _ _ _ q108 q137 q143)) (Cash.Proof.mulL _ _ _ _ _ _ q409 q414 q415) :); have q419 := (Cash.Proof.hadd _ _ _ _ _ q416 q418 (@Cash.Proof.left0 _ _ _ q162 _ _ _
     (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q162)) :); have q431 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q395 q419 q430 :);
     have q440 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q372 q373) q431 q439 :); (Cash.Proof.hfalse q440 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q442) q359 q441 :) :); have q579 := (fun
     (q445 : Cash.Proof.Holds Cash.Proof.Kind.gt q446) => have q460 := (fun (q457 : Cash.Proof.Holds Cash.Proof.Kind.eq q341) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q457 q445 q458) :); have q461 := (Or.resolve_right
     (Or.imp q450 q456 (And.right q294)) q460 :); have q462 := (Cash.Proof.hadd _ _ _ _ _ q445 q461 (@Cash.Proof.right0 _ _ _ _ q446 _ _ (@Cash.Proof.right1 _ _ _ q341 q446 _ _ q452 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
     have q463 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q348 q462 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q465 := (fun (q447 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q101 (Cash.Proof.node q344 q102))) => have q464 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q447 q463 (@Cash.Proof.both _ _ q101 _ _ _ _ _ _ q95 (@Cash.Proof.both _ _ q344 q102 _ _ _ _ _ q442 q98 (@Cash.Proof.azl
     (Scale.R g) q10 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q464 :) :); have q466 := (Or.resolve_left (Or.imp q364 q368 (And.right q347)) q465 :); have q468 := (Cash.Proof.heqMul _ _ _
     (Cash.Proof.heqMul _ _ _ q466 q467) q61 :); have q478 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q461 q476) q477 :); have q520 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q478 q501) q338
     (Cash.Proof.both _ _ _ _ _ _ _ q513 q517 q519) :); have q542 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q461 q476) q541 :); have q566 := (Cash.Proof.heqMul _ _ _ q542 (Cash.Proof.mulL _ _ _ _ _ _ q554 q564 q565) :);
     have q577 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q520 q566 q576 :); have q578 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q468 q351) q577 q289 :); (Cash.Proof.hfalse q578 :) :);
     (Or.elim (Cash.Proof.branchWeak _ _ q458) q444 q579 :)
   have q583 := fun (q1 : ¬q6 = q7) => Or.elim (Or.imp q74 q88 (Cash.Proof.neCases _ _ _ q1)) q337 q581
   exact Classical.byContradiction q583)

variable {X Y}

theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr := by (suffices q0 : ∀ (x y : Scale.R g), x ≤ y → x ≤ y from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                    have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                    have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : q3 ≤ q4) => q0 _ _ q5
                                                    have q7 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q6)
                                                    exact Joint.stat_le _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2) q7); intro _ _ _); 
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2 qi3
                                                                   have q2 := @Scale.instIsStrictOrderedRingR g
                                                                   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                   have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q4
                                                                   have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q5 q6
                                                                   have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 qi3
                                                                   have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q9
                                                                   have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q10 q11
                                                                   have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q15 := Cash.Proof.both _ _ _ _ _ _ _ q14 q9 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                   have q17 := fun (q1 : ¬qi1 ≤ qi2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                                     (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q15) :)
                                                                   exact Classical.byContradiction q17)

theorem eq_of_le_of_tr_ge (h : X ≤ Y) (e : Y.tr ≤ X.tr) : X = Y := by
  (focus (suffices q00 : (∀ (x y : Scale.R g), x ≤ y → x ≤ y) ∧ (∀ (x y : Scale.R g), x ≤ y → y = x → x = y) from (by
      obtain ⟨q0, q01⟩ := q00
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : q3 ≤ q4) => q0 _ _ q5
      have q7 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q6)
      have q8 := Joint.scalarLE _ (Joint.stat_tr _ q2) (Joint.stat_tr _ q1) e q7
      have q13 := fun (q9 : Scale.R g) (q10 : Scale.R g) (q11 : q9 ≤ q10) (q12 : q10 = q9) => q01 _ _ q11 q12
      have q14 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q13)
      exact Iff.mpr (Joint.rep_eq _ q1 q2) (Joint.peel _ _ q8 q14)); refine ⟨?_, ?_⟩; intro _ _ _; rotate_left; intro _ _ _ _; rotate_left)) <;> 
                         (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 qi3
                             have q2 := @Scale.instIsStrictOrderedRingR g
                             let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                             have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q4
                             have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q5 q6
                             have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 qi3
                             have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q9
                             have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q10 q11
                             have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q15 := Cash.Proof.both _ _ _ _ _ _ _ q14 q9 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                             have q17 := fun (q1 : ¬qi1 ≤ qi2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q13 q15) :)
                             exact Classical.byContradiction q17)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ qi3
                             have q2 := @Scale.instIsStrictOrderedRingR g
                             let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                             have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q4
                             have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                             have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q5 q6
                             have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q7 qi3
                             have q9 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                             have q11 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                             have q13 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                             have q14 := Cash.Proof.heqMul _ _ _ q8 (Cash.Proof.mulL _ _ _ _ _ _ q10 q12 q13)
                             have q17 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 qi2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ qi2 qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) (@Cash.Proof.normNeg _ _ qi1 _ _
                               (@Cash.Proof.normAtom (Scale.R g) q3 qi1) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q13) q15
                             have q19 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt qi2 qi1) => Cash.Proof.certify _ _ _ _ q7 q18
                             have q21 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q22 := Cash.Proof.both _ _ _ _ _ _ _ q4 q21 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                             have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
                             have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                             have q25 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                             have q26 := Cash.Proof.heqMul _ _ _ q14 (Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q25)
                             have q28 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                               (Cash.Proof.pre qi1 1 Cash.Proof.eps)))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q26 q22)
                             have q31 := fun (q1 : ¬qi1 = qi2) => have q29 := (Or.resolve_left (Or.imp q17 q19 (Cash.Proof.neCases _ _ _ q1)) q28 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q14 q29 q22) :)
                             exact Classical.byContradiction q31))

theorem shift_mono (h : X ≤ Y) {a b : g.R} (e : a ≤ b) : X.shift a ≤ Y.shift b := by
  (suffices q0 : ∀ (x y : Scale.R g), x ≤ y → x + a ≤ y + b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.rep_le _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ b q2)
      have q7 := fun (q4 : Scale.R g) (q5 : Scale.R g) (q6 : q4 ≤ q5) => q0 _ _ q6
      have q8 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
      exact Iff.mpr q3 q8); intro _ _ _); (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2 qi3
                                           have q2 := @Scale.instIsStrictOrderedRingR g
                                           let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                           have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q4
                                           have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q5 q6
                                           have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 qi3
                                           have q9 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                           have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) (@Cash.Proof.normAtom (Scale.R g) q3 a) q9
                                           have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q12 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 b _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.ajs _ _ _ _)) q13
                                           have q15 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                           have q16 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                           have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.aj _ _ _ _)
                                           have q19 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q19
                                           have q21 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                           have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 b) q20 q21
                                           have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 e
                                           have q25 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q26 := Cash.Proof.both _ _ _ _ _ _ _ q25 q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q28 := fun (q1 : ¬qi1 + a ≤ qi2 + b) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q14 q17) (Cash.Proof.negLE _ _ _ q1) :);
                                             have q24 := (Cash.Proof.hadd _ _ _ _ _ q18 q23 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                                             (@Cash.Proof.left1 _ _ _ _ _ _ _ q19 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q24 q26 :); (Cash.Proof.hfalse q27 :)
                                           exact Classical.byContradiction q28)

theorem smul_mono (h : X ≤ Y) (t : g.R) : t • X ≤ t • Y := by (suffices q0 : ∀ (x y : Scale.R g), x ≤ y → max t 0 * x ≤ max t 0 * y from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                  have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                                                  have q3 := Joint.rep_le _ (Joint.rep_smul _ t q1) (Joint.rep_smul _ t q2)
                                                                  have q7 := fun (q4 : Scale.R g) (q5 : Scale.R g) (q6 : q4 ≤ q5) => q0 _ _ q6
                                                                  have q8 := Joint.peel _ _ (Iff.mp (Joint.rep_le _ q1 q2) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
                                                                  exact Iff.mpr q3 q8); intro _ _ _); (set_option backward.isDefEq.respectTransparency false in
                                                                                                       rename_i qi1 qi2 qi3
                                                                                                       have q2 := @Scale.instIsStrictOrderedRingR g
                                                                                                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                                                       have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                       have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q4
                                                                                                       have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                         (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                                       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q5 q6
                                                                                                       have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 qi3
                                                                                                       have q9 := And.right (@Cash.Rules.max_rule (Scale.R g) q3 t 0)
                                                                                                       have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _)
                                                                                                         (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q9)
                                                                                                       have q11 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (max t 0) _ _ _ 1 q11) rfl
                                                                                                       have q13 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                                       have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (max t 0) _ _ _ 1 q13) rfl
                                                                                                       have q15 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi1 1 Cash.Proof.eps)))
                                                                                                         (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)))
                                                                                                       have q16 := Cash.Proof.hmul _ _ _ _ _ q8 q10 (Cash.Proof.mulL _ _ _ _ _ _ q12 q14 q15)
                                                                                                       have q17 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q17) rfl
                                                                                                       have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (max t 0)) (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q18
                                                                                                       have q20 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                                                                                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max t 0) _ _ _ 1 q20) rfl
                                                                                                       have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (max t 0)) (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q21
                                                                                                       have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (max t 0) 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                                                                                         (⟨0, 1, 0⟩) rfl
                                                                                                       have q24 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q22 q23) (@Cash.Proof.ajs _ _ _ _)
                                                                                                       have q27 := fun (q1 : ¬max t 0 * qi1 ≤ max t 0 * qi2) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24
                                                                                                         (Cash.Proof.negLE _ _ _ q1) :); have q26 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q16 q25 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q23
                                                                                                         (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q26 :)
                                                                                                       exact Classical.byContradiction q27)

theorem seg_mono {U Z : V.Pt} (h : X ≤ Y) (k : U ≤ Z) (t : g.R) :
    X.seg U t ≤ Y.seg Z t :=
  add_le_add_pt (smul_mono h _) (smul_mono k _)

/-! ## Box -/

theorem box.mono {a b : g.R} (h : X.box a) (e : a ≤ b) : X.box b := by
  (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → |x| ≤ b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
      have q5 := fun (q2 : Scale.R g) (q3 : Scale.R g) (q4 : |q2| ≤ a) => q0 _ q3 q4
      have q6 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X X _ X _ a q1) h) (@Joint.last _ A V X X (joint X X) _ q5)
      exact Iff.mpr (Joint.rep_box _ b q1) q6); intro _ _ _); (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 _ qi2
                                                               have q2 := @Scale.instIsStrictOrderedRingR g
                                                               let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                               have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q4
                                                               have q6 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 b) q5 q6
                                                               have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 e
                                                               have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 b) q9
                                                               have q11 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |qi1| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q10 q11
                                                               have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi1| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q14
                                                               have q16 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1| 1 Cash.Proof.eps))
                                                               have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q15 q16
                                                               have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 qi2
                                                               have q20 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q9 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                               have q23 := fun (q1 : ¬|qi1| ≤ b) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q13 q18
                                                                 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q14 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                                                                 have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q19 q21 :); (Cash.Proof.hfalse q22 :)
                                                               exact Classical.byContradiction q23)

theorem box.add {a b : g.R} (h : X.box a) (k : Y.box b) : (X+Y).box (a+b) := by
  (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → |y| ≤ b → |x + y| ≤ a + b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q7 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : |q3| ≤ a) (q6 : |q4| ≤ b) => q0 _ _ q5 q6
      have q8 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ X _ a q1) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
      have q9 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ Y _ b q2) k) q8
      exact Iff.mpr (Joint.rep_box _ (a + b) (Joint.rep_add _ q1 q2)) q9); intro _ _ _ _); 
                      (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 qi3 qi4
                       let q2 := qi1 + qi2
                       have q4 := @Scale.instIsStrictOrderedRingR g
                       let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                       let q6 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                       let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                       let q8 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                       let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                       have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 qi1) (@Cash.Proof.normAtom (Scale.R g) q5 qi2) (@Cash.Proof.aj (Scale.R g) q5 q7 q9)
                       let q11 := Cash.Proof.pre |q2| 1 Cash.Proof.eps
                       have q12 := @Cash.Proof.cLeaf (Scale.R g) q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|q2|)) q12
                       let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                       let q15 := Cash.Proof.node q14 q7
                       have q16 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q7 q14) (@Cash.Proof.aj (Scale.R g) q5 q15 q9)
                       have q18 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q10 q13 q16) q3
                       have q20 := @Cash.Proof.cLeaf (Scale.R g) q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q21 := @Cash.Proof.cLeaf (Scale.R g) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                       let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                       let q24 := Cash.Proof.node q14 q23
                       have q25 := @Cash.Proof.aj (Scale.R g) q5 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                       have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q23 q14) q25
                       have q27 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q10 q22) q13 q26
                       have q29 := fun (q19 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q27 q19
                       have q30 := And.right (@Cash.Rules.abs_rule (Scale.R g) q5 q2)
                       have q32 := And.right (@Cash.Rules.abs_rule (Scale.R g) q5 qi2)
                       have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi2 _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ qi2 q9 _ (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q21)
                         (@Cash.Proof.ajs _ _ _ _)) (And.left q32)
                       let q34 := Cash.Proof.pre b 1 Cash.Proof.eps
                       have q35 := @Cash.Proof.cLeaf (Scale.R g) q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q36 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                       have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.ajs _ _ _ _)) q37
                       have q39 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                       have q40 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                       have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|q2|)) q38 (Cash.Proof.right0 _ _ _ _ _ q39 q40)
                       have q44 := And.right (@Cash.Rules.abs_rule (Scale.R g) q5 qi1)
                       have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ q23 _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ qi1 q7 q23 (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q20)
                         (@Cash.Proof.ajs _ _ _ q23)) (And.left q44)
                       have q46 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre |qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|qi2|)) q46
                       let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                       let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi2| 1 Cash.Proof.eps)
                       have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 b) q47 (@Cash.Proof.aj (Scale.R g) q5 q48 q49)
                       have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 qi4
                       have q52 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre |qi1| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (|qi1|)) q52
                       let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                       have q55 := @Cash.Proof.aj (Scale.R g) q5 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi1| 1 Cash.Proof.eps))
                       have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 a) q53 q55
                       have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 qi3
                       have q58 := Cash.Proof.hadd _ _ _ _ _ q51 q57 (@Cash.Proof.left1 _ _ q48 q49 _ _ _ (@Cash.Proof.right1 _ _ q54 _ q49 _ _ (@Cash.Proof.aj _ _ q49 _) (@Cash.Proof.aj _ _ q54 _)) (@Cash.Proof.aj _ _ q48 _))
                       have q59 := Cash.Proof.right1 _ _ _ _ _ q52 (@Cash.Proof.azr (Scale.R g) q5 q49)
                       have q60 := Cash.Proof.right1 _ _ _ _ _ q59 (@Cash.Proof.aj (Scale.R g) q5 q54 q49)
                       have q61 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node q23 q48) (Cash.Proof.node q54 q49)
                       have q62 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q23 q48) q60 q61
                       have q63 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q45 q58 q62
                       have q64 := @Cash.Proof.cLeaf (Scale.R g) q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q65 := Cash.Proof.both _ _ _ _ _ _ _ q20 q64 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                       have q66 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q67 := Cash.Proof.right0 _ _ _ _ _ q66 (@Cash.Proof.azl (Scale.R g) q5 q49)
                       have q68 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.aj (Scale.R g) q5 q9 q49)
                       have q69 := @Cash.Proof.azl (Scale.R g) q5 (Cash.Proof.node q9 q49)
                       have q71 := @Cash.Proof.cLeaf (Scale.R g) q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q72 := Cash.Proof.both _ _ _ _ _ _ _ q71 q46 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                       have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q9 _ (@Cash.Proof.normAtom (Scale.R g) q5 (|qi2|)) (@Cash.Proof.normNeg _ _ _ _ q9 (@Cash.Proof.normNeg _ _ qi2 q9 _
                         (@Cash.Proof.normAtom (Scale.R g) q5 qi2) q21) q71) (@Cash.Proof.ajs _ _ _ q9)) (And.left (And.right q32))
                       have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q7 _ (@Cash.Proof.normAtom (Scale.R g) q5 (|qi1|)) (@Cash.Proof.normNeg _ _ _ q23 q7 (@Cash.Proof.normNeg _ _ qi1 q7 q23
                         (@Cash.Proof.normAtom (Scale.R g) q5 qi1) q20) (@Cash.Proof.cLeaf _ _ q6 _ _ rfl)) (@Cash.Proof.ajs _ _ _ q7)) (And.left (And.right q44))
                       have q79 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q78 q58 (@Cash.Proof.both _ _ q7 _ q48 _ _ _ _ (@Cash.Proof.aj _ _ q7 q48) q60 (@Cash.Proof.aj _ _ _ _))
                       have q81 := Cash.Proof.both _ _ _ _ _ _ _ q21 q46 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
                       have q85 := fun (q1 : ¬|q2| ≤ a + b) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (Cash.Proof.negLE _ _ _ q1) :); have q74 := (fun (q31 : Cash.Proof.Holds Cash.Proof.Kind.eq
                         (Cash.Proof.node q15 q9)) => have q43 := (Cash.Proof.hadd _ _ _ _ _ q31 q42 (@Cash.Proof.both _ _ q15 q9 _ _ _ _ _ (@Cash.Proof.both _ _ q14 q7 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) (@Cash.Proof.aj _ _ q7 _)
                         (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q9 _) (@Cash.Proof.aj _ _ _ _)) :); have q70 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q43 q63 (Cash.Proof.both _ _ _ _ _ _ _ q65 q68 q69) :);
                         have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q70 q72 :); (Cash.Proof.hfalse q73 :) :); have q83 := (fun (q75 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q24 (Cash.Proof.leaf
                         ⟨0, 1, 0⟩ q8))) => have q77 := (Cash.Proof.hadd _ _ _ _ _ q75 q42 (@Cash.Proof.both _ _ q24 _ _ _ _ _ _ (@Cash.Proof.both _ _ q14 q23 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) (@Cash.Proof.aj _ _ q23 _)
                         (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q77 q79 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
                         (@Cash.Proof.both _ _ q23 _ q7 q48 _ _ _ (@Cash.Proof.cLeaf _ _ q6 _ _ rfl) q64 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.left1 _ _ _ _ _ q49 _ q67 (@Cash.Proof.aj _ _ _ q49))
                         (@Cash.Proof.azl _ _ _)) :); have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q80 q81 :); (Cash.Proof.hfalse q82 :) :); (Or.elim (Or.imp q18 q29 (And.right (And.right q30))) q74 q83 :)
                       exact Classical.byContradiction q85)

theorem box.smul {a : g.R} (h : X.box a) (t : g.R) : (t • X).box (max t 0 * a) := by
  (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → |max t 0 * x| ≤ max t 0 * a from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
      have q2 := Joint.rep_box _ (max t 0 * a) (Joint.rep_smul _ t q1)
      have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : |q3| ≤ a) => q0 _ q4 q5
      have q7 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X X _ X _ a q1) h) (@Joint.last _ A V X X (joint X X) _ q6)
      exact Iff.mpr q2 q7); intro _ _ _); (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _ qi2
                                           let q2 := max t 0
                                           let q3 := q2 * qi1
                                           let q4 := |q3|
                                           have q5 := @Scale.instIsStrictOrderedRingR g
                                           let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                           have q7 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 t 0)
                                           have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                             (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q7)
                                           let q9 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                           have q10 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q10
                                           have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q13 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                                           have q14 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|)) (Cash.Proof.normNeg _ _ _ q11 q12) q14
                                           have q16 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 qi1)
                                           have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (And.left (And.right q16))
                                           have q18 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q9)
                                           have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                           have q20 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q13)
                                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                           let q22 := Cash.Proof.pre q2 1 q9
                                           let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                           let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q13)
                                           have q25 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs (Scale.R g) q6 q23 q24)
                                           have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q19
                                           let q28 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                           have q29 := @Cash.Proof.cLeaf (Scale.R g) q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) q29
                                           let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                           have q32 := Cash.Proof.normSub _ _ _ _ _ q27 q30 (@Cash.Proof.ajs (Scale.R g) q6 q23 q31)
                                           have q34 := fun (q26 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 q26
                                           have q36 := @Cash.Proof.cLeaf (Scale.R g) q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                           have q38 := @Cash.Proof.normNeg (Scale.R g) _ q3 q23 q37 q27 q36
                                           have q39 := Cash.Proof.normSub _ _ _ _ _ q38 q30 (@Cash.Proof.ajs (Scale.R g) q6 q37 q31)
                                           have q41 := fun (q35 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q35
                                           have q42 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q3)
                                           have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|)) q11 (@Cash.Proof.ajs _ _ _ _)) (And.left q16)
                                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                                           have q46 := @Cash.Proof.mulR (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q37 q24
                                             (Cash.Proof.node q24 q37) q45 q21 (@Cash.Proof.ajs (Scale.R g) q6 q37 q24)
                                           have q47 := @Cash.Proof.cLeaf (Scale.R g) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|)) q47
                                           have q49 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                           have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 a) q48 q49
                                           have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 qi2
                                           have q52 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                           have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q52) rfl
                                           have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                                           let q55 := Cash.Proof.pre q2 1 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                           have q56 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q13))
                                           have q57 := Cash.Proof.hmul _ _ _ _ _ q8 q51 (Cash.Proof.mulR _ _ _ _ _ _ q53 q54 q56)
                                           have q58 := @Cash.Proof.cLeaf (Scale.R g) q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 a) q53
                                           have q60 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                           have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (Cash.Proof.normNeg _ _ _ q59 q58) q60
                                           have q70 := fun (q1 : ¬q4 ≤ q2 * a) => have q62 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 (Cash.Proof.negLE _ _ _ q1) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q57 q62
                                             (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) q58 (@Cash.Proof.azr _ _ _)) :); have q64 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                             (Cash.Proof.hmul _ _ _ _ _ q8 q44 q46) q63 (@Cash.Proof.left0 _ _ q24 q37 _ _ _ (@Cash.Proof.right1 _ _ _ _ q24 _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                                             (@Cash.Proof.aj _ _ _ q37)) :); have q66 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q31 q23)) => have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q64
                                             (@Cash.Proof.both _ _ q31 q23 _ q37 _ _ _ (@Cash.Proof.cLeaf _ _ q28 _ _ rfl) q36 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q65 :) :); have q67 := (Or.resolve_left (Or.imp q34 q41
                                             (And.right (And.right q42))) q66 :); have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q63 (@Cash.Proof.left0 _ _ q31 q37 _ _ _ (@Cash.Proof.right0 _ _ _ _ q31 _ _
                                             (@Cash.Proof.cLeaf _ _ q28 _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ q37)) :); have q69 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                             (Cash.Proof.hmul _ _ _ _ _ q8 q17 q25) q68 (@Cash.Proof.both _ _ q24 q23 _ q37 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q36 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q69 :)
                                           exact Classical.byContradiction q70)

theorem box.seg {a : g.R} (h : X.box a) (k : Y.box a) (t : g.R) :
    (X.seg Y t).box a :=
  ⟨by simpa using seg_mono h.1 k.1 t, by simpa using seg_mono h.2 k.2 t⟩

theorem box.clip {a : g.R} (h : X.box a) : X.clip a = X := by (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → min (max x (-a)) a = x from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                  have q5 := fun (q2 : Scale.R g) (q3 : Scale.R g) (q4 : |q2| ≤ a) => q0 _ q3 q4
                                                                  have q6 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X X _ X _ a q1) h) (@Joint.last _ A V X X (joint X X) _ q5)
                                                                  exact Iff.mpr (Joint.rep_eq _ (Joint.rep_clip _ a q1) q1) q6); intro _ _ _); 
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1 _ qi2
                                                                               let q2 := max qi1 (-a)
                                                                               let q3 := min q2 a
                                                                               have q5 := @Scale.instIsStrictOrderedRingR g
                                                                               let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                                                                               let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                               have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q8
                                                                               let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                                                                               let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q9 (@Cash.Proof.aj (Scale.R g) q6 q10 q11)
                                                                               have q13 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 qi1) => @Cash.Proof.certify _ q6 _ _ _ _ q12 q4
                                                                               have q15 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q15
                                                                               have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q16 (@Cash.Proof.ajs _ _ _ _)
                                                                               have q18 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt qi1 q3) => Cash.Proof.certify _ _ _ _ q17 q14
                                                                               have q22 := fun (q20 : min q2 a = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q11 _ (@Cash.Proof.normAtom _ _ q2) q9
                                                                                 (@Cash.Proof.ajs _ _ _ q11)) q20
                                                                               have q25 := fun (q23 : min q2 a = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ a q3 _ q11 _ (@Cash.Proof.normAtom _ _ a) q9
                                                                                 (@Cash.Proof.ajs _ _ _ q11)) q23
                                                                               have q26 := And.right (@Cash.Rules.min_rule (Scale.R g) q6 q2 a)
                                                                               let q28 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                               have q29 := And.left (@Cash.Rules.max_rule (Scale.R g) q6 qi1 (-a))
                                                                               have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 qi1 _ _ _ (@Cash.Proof.normAtom _ _ q2) q16 (@Cash.Proof.ajs _ _ _ _)) q29
                                                                               have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q7) rfl
                                                                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q28) rfl
                                                                               have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj _ _ _ _)
                                                                               let q38 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                               let q39 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                                                                               have q40 := @Cash.Proof.cLeaf (Scale.R g) q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|)) q40
                                                                               have q42 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                                                               have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 a) q41 q42
                                                                               have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 qi2
                                                                               have q45 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 qi1)
                                                                               have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|)) q16
                                                                                 (@Cash.Proof.aj _ _ _ _)) (And.left q45)
                                                                               have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q38) rfl
                                                                               have q48 := Cash.Proof.mulL _ _ _ _ _ _ q31 q47 (@Cash.Proof.aj _ _ _ _)
                                                                               have q51 := @Cash.Proof.cLeaf (Scale.R g) q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q52 := @Cash.Proof.cLeaf (Scale.R g) q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                                                                               have q56 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q10 q11)) => have q36 := (fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28))) => have q34 := (Cash.Proof.hadd _ _ _ _ _ q19 (Cash.Proof.heqMul _ _ _ q27 q33)
                                                                                 (@Cash.Proof.left1 _ _ q10 q11 _ _ _ (@Cash.Proof.right0 _ _ _ _ q11 _ _ (@Cash.Proof.cLeaf _ _ q7 _ _ rfl) (@Cash.Proof.azl _ _ _))
                                                                                 (@Cash.Proof.aj _ _ q10 _)) :); have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q34 (@Cash.Proof.both _ _ _ _ q10 _ _ _ _
                                                                                 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ q28 _ _ rfl) (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q35 :) :); have q55 := (fun
                                                                                 (q37 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38))) => have q49 := (Cash.Proof.hadd _ _ _ _ _ q46
                                                                                 (Cash.Proof.heqMul _ _ _ q37 q48) (@Cash.Proof.aj _ _ _ _) :); have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q19 q49
                                                                                 (@Cash.Proof.both _ _ q10 q11 _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ q10 _ _ q15 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.right0 _ _ _ _ q11 _ _
                                                                                 (@Cash.Proof.cLeaf _ _ q7 _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                                                                                 have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q50 q53 :); (Cash.Proof.hfalse q54 :) :); (Or.elim (Or.imp q22 q25 (And.right q26)) q36 q55 :)
                                                                               have q59 := @Cash.Proof.cLeaf (Scale.R g) q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q59
                                                                               have q61 := @Cash.Proof.aj (Scale.R g) q6 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                                                               have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q60 q61
                                                                               have q64 := fun (q58 : max qi1 (-a) = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 q58
                                                                               have q67 := fun (q65 : max qi1 (-a) = -a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ (@Cash.Proof.normNeg _ _ a _ _
                                                                                 (@Cash.Proof.normAtom (Scale.R g) q6 a) q52) q60 (@Cash.Proof.aj _ _ _ _)) q65
                                                                               have q68 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 qi1 (-a))
                                                                               have q70 := And.left (@Cash.Rules.min_rule (Scale.R g) q6 q2 a)
                                                                               have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q11 _ (@Cash.Proof.normAtom (Scale.R g) q6 q2) q9
                                                                                 (@Cash.Proof.ajs _ _ _ q11)) q70
                                                                               have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q10 _ (@Cash.Proof.normAtom (Scale.R g) q6 (|qi1|))
                                                                                 (@Cash.Proof.normNeg _ _ _ _ q10 q16 (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ q10)) (And.left (And.right q45))
                                                                               have q78 := Cash.Proof.hadd _ _ _ _ _ q77 q71 (@Cash.Proof.aj _ _ _ _)
                                                                               have q79 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                                               have q81 := Cash.Proof.right1 _ _ _ _ _ q79 (@Cash.Proof.azr (Scale.R g) q6 q80)
                                                                               let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                                               have q83 := @Cash.Proof.cLeaf (Scale.R g) q6 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q84 := Cash.Proof.left1 _ _ _ _ _ q83 (@Cash.Proof.azr (Scale.R g) q6 q82)
                                                                               have q85 := Cash.Proof.both _ _ _ _ _ _ _ q8 q84 (@Cash.Proof.azl (Scale.R g) q6 q82)
                                                                               have q86 := Cash.Proof.both _ _ _ _ _ _ _ q81 q85 (@Cash.Proof.aj (Scale.R g) q6 q80 q82)
                                                                               have q89 := fun (q57 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                 ⟨1, 0, 0⟩ q7))) => have q72 := (Cash.Proof.hadd _ _ _ _ _ q57 q71 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ q11 _ _ _ _ q8
                                                                                 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q74 := (fun (q69 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 (Cash.Proof.leaf
                                                                                 ⟨0, 1, 0⟩ q28))) => have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q72 (@Cash.Proof.both _ _ q10 _ _ _ _ _ _ q15
                                                                                 (@Cash.Proof.cLeaf _ _ q28 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q73 :) :); have q75 := (Or.resolve_left
                                                                                 (Or.imp q64 q67 (And.right q68)) q74 :); have q76 := (Cash.Proof.hadd _ _ _ _ _ q75 q57 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
                                                                                 (@Cash.Proof.aj _ _ _ _)) :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q76 q78 q86 :);
                                                                                 have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q87 q53 :); (Cash.Proof.hfalse q88 :)
                                                                               have q91 := fun (q1 : ¬q3 = qi1) => Or.elim (Or.imp q13 q18 (Cash.Proof.neCases _ _ _ q1)) q56 q89
                                                                               exact Classical.byContradiction q91)

theorem box_zero {a : g.R} (h : 0 ≤ a) : (0 : V.Pt).box a := by (suffices q0 : ∀ (x y : Scale.R g), |0| ≤ a from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q1 := Joint.rep_box _ a (@Joint.rep_zero g A V 0 0 (joint 0 0))
                                                                    have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                                    exact Iff.mpr q1 (@Joint.last _ A V 0 0 (joint 0 0) _ q4)); intro _ _); (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                             have q3 := @Scale.instIsStrictOrderedRingR g
                                                                                                                                             let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                                                                                                             have q5 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre |0| 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                                                               (⟨0, 1, 0⟩) rfl
                                                                                                                                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|0|)) q5
                                                                                                                                             have q7 := @Cash.Proof.azl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                                               (Cash.Proof.pre |0| 1 Cash.Proof.eps))
                                                                                                                                             have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) q6 q7
                                                                                                                                             have q10 := fun (q2 : @Eq (Scale.R g) (|0|) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
                                                                                                                                             have q13 := fun (q11 : @Eq (Scale.R g) (|0|) (-0)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _
                                                                                                                                               (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
                                                                                                                                               (Scale.R g) q4) (@Cash.Proof.azl _ _ _)) q6 q7) q11
                                                                                                                                             have q14 := And.right (@Cash.Rules.abs_rule (Scale.R g) q4 0)
                                                                                                                                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl
                                                                                                                                               (Scale.R g) q4 Cash.Proof.z)
                                                                                                                                             have q17 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                                                                               (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                                                                                                             have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q16 q17
                                                                                                                                             have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 h
                                                                                                                                             have q20 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                                                               (⟨0, 1, 0⟩) rfl
                                                                                                                                             have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q20
                                                                                                                                             have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|0|)) q21
                                                                                                                                               (@Cash.Proof.aj _ _ _ _)
                                                                                                                                             have q28 := fun (q1 : ¬|0| ≤ a) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22
                                                                                                                                               (Cash.Proof.negLE _ _ _ q1) :); have q26 := (fun (q15 : @Cash.Proof.Holds
                                                                                                                                               (Scale.R g) _ Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                                                               (Cash.Proof.pre |0| 1 Cash.Proof.eps))) => have q24 := (Cash.Proof.hadd _ _ _ _ _ q23 q15
                                                                                                                                               (@Cash.Proof.left0 _ _ _ _ _ _ _ q5 (@Cash.Proof.azl _ _ _)) :);
                                                                                                                                               have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q24 q20 :);
                                                                                                                                               (Cash.Proof.hfalse q25 :) :); (Or.elim (Or.imp q10 q13 (And.right (And.right q14))) q26 q26 :)
                                                                                                                                             exact Classical.byContradiction q28)

theorem clip_box (X : V.Pt) {a : g.R} (h : 0 ≤ a) : (X.clip a).box a := by (suffices q0 : ∀ (x y : Scale.R g), |min (max x (-a)) a| ≤ a from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
                                                                               have q4 := fun (q2 : Scale.R g) (q3 : Scale.R g) => q0 q2 q3
                                                                               exact Iff.mpr (Joint.rep_box _ a (Joint.rep_clip _ a q1)) (@Joint.last _ A V X X (joint X X) _ q4)); intro _ _); 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 _
                                                                                    let q2 := max qi1 (-a)
                                                                                    let q3 := min q2 a
                                                                                    let q4 := |q3|
                                                                                    have q6 := @Scale.instIsStrictOrderedRingR g
                                                                                    let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                                                    let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                                    have q9 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q4) q9
                                                                                    let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                    let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                                    let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                                    have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q10 (@Cash.Proof.aj (Scale.R g) q7 q12 q13)
                                                                                    have q16 := fun (q5 : |q3| = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q5
                                                                                    have q18 := @Cash.Proof.cLeaf (Scale.R g) q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) q18
                                                                                    let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                                    have q21 := Cash.Proof.normSub _ _ _ _ _ q19 q10 (@Cash.Proof.aj (Scale.R g) q7 q20 q13)
                                                                                    have q23 := fun (q17 : |q3| = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q17
                                                                                    have q24 := And.right (@Cash.Rules.abs_rule (Scale.R g) q7 q3)
                                                                                    have q26 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 q2 a)
                                                                                    have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ a q3 _ q20 _ (@Cash.Proof.normAtom _ _ a) q19 (@Cash.Proof.ajs _ _ _ q20))
                                                                                      (And.left q26)
                                                                                    let q28 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                    have q29 := @Cash.Proof.cLeaf (Scale.R g) q7 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 a) q29
                                                                                    have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q4) q30 (@Cash.Proof.aj _ _ _ _)
                                                                                    have q34 := @Cash.Proof.cLeaf (Scale.R g) q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q35 := Cash.Proof.both _ _ _ _ _ _ _ q34 q29 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                    have q39 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 qi1 (-a))
                                                                                    have q40 := @Cash.Proof.cLeaf (Scale.R g) q7 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) (Cash.Proof.normNeg _ _ _ q30 q40) (@Cash.Proof.ajs _ _ _ _)
                                                                                    have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (And.left q39)
                                                                                    have q45 := fun (q43 : min q2 a = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q20 _ (@Cash.Proof.normAtom
                                                                                      (Scale.R g) q7 q2) q19 (@Cash.Proof.ajs _ _ _ q20)) q43
                                                                                    have q48 := fun (q46 : min q2 a = a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ a q3 _ q20 _ (@Cash.Proof.normAtom
                                                                                      (Scale.R g) q7 a) q19 (@Cash.Proof.ajs _ _ _ q20)) q46
                                                                                    let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                                                    have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q11) rfl
                                                                                    have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q28) rfl
                                                                                    have q53 := @Cash.Proof.aj (Scale.R g) q7 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                                                                    have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                    have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 a) q55 (@Cash.Proof.azr (Scale.R g) q7 q50)
                                                                                    have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 h
                                                                                    have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q28) rfl
                                                                                    have q59 := Cash.Proof.hmul _ _ _ _ _ q57 (@Cash.Proof.hpos (Scale.R g) q7 (⟨2, 0, 0⟩) rfl) q58
                                                                                    have q60 := @Cash.Proof.aLeaf (Scale.R g) q7 q28 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q61 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q50
                                                                                    have q64 := Cash.Proof.both _ _ _ _ _ _ _ q18 q40 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                                                    have q68 := @Cash.Proof.epsR (Scale.R g) q7 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q68 rfl
                                                                                    have q70 := Cash.Proof.mulL _ _ _ _ _ _ q51 q69 (@Cash.Proof.aj _ _ q12 _)
                                                                                    have q76 := fun (q1 : ¬q4 ≤ a) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (fun
                                                                                      (q25 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q12 q13)) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q32 q25 (@Cash.Proof.left0 _ _ _ _ _ q12 _
                                                                                      (@Cash.Proof.right1 _ _ q12 q13 _ _ q12 q9 (@Cash.Proof.azr _ _ q12)) (@Cash.Proof.aj _ _ q12 _)) :);
                                                                                      have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q33 q35 :); (Cash.Proof.hfalse q36 :) :);
                                                                                      have q62 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q59 q32 (Cash.Proof.right1 _ _ _ _ _ q60 q61) :); have q74 := (fun
                                                                                      (q38 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q13)) => have q63 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q62 q38
                                                                                      (@Cash.Proof.left0 _ _ _ q50 _ q20 _ (@Cash.Proof.right1 _ _ q20 q13 _ _ q20 q9 (@Cash.Proof.azr _ _ q20)) (@Cash.Proof.aj _ _ q20 q50)) :);
                                                                                      have q66 := (fun (q49 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q20 q50)) => have q54 := (Cash.Proof.heqMul _ _ _ q49
                                                                                      (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q53) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54 q63 q64 :); (Cash.Proof.hfalse q65 :) :);
                                                                                      have q67 := (Or.resolve_right (Or.imp q45 q48 (And.right q26)) q66 :); have q71 := (Cash.Proof.hadd _ _ _ _ _ q38 (Cash.Proof.heqMul _ _ _ q67 q70)
                                                                                      (@Cash.Proof.right0 _ _ q12 _ _ q13 _ (@Cash.Proof.left0 _ _ q20 q13 q12 _ q13 q34 (@Cash.Proof.azl _ _ q13)) (@Cash.Proof.aj _ _ q13 _)) :);
                                                                                      have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q32 q71 (@Cash.Proof.both _ _ _ _ q13 _ _ _ _ q9 (@Cash.Proof.aj _ _ _ _)
                                                                                      (@Cash.Proof.azl _ _ _)) :); have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q72 (@Cash.Proof.both _ _ q50 _ _ _ _ _ _ q29
                                                                                      (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q73 :) :);
                                                                                      (Or.elim (Or.imp q16 q23 (And.right (And.right q24))) q37 q74 :)
                                                                                    exact Classical.byContradiction q76)

theorem box.norm_sq {a : g.R} (h : X.box a) : X.norm ^ 2 ≤ a^2 * V.mass := by
  (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → x ^ 2 ≤ a ^ 2 * 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
      have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
      have q6 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : |q3| ≤ a) => q0 _ q4 q5
      have q7 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X X _ X _ a q1) h) (@Joint.last _ A V X X (joint X X) _ q6)
      exact Joint.stat_le _ (Joint.stat_norm _ q1) (Joint.stat_mul _ (a ^ 2) q2) q7); intro _ _ _); 
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _ qi2
                   have q2 := @Scale.instIsStrictOrderedRingR g
                   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                   let q4 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                   have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q5
                   have q7 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q6 q7
                   have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 qi2
                   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                   have q11 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q10 q11
                   have q13 := And.left (@Cash.Rules.abs_rule (Scale.R g) q3 qi1)
                   have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q13
                   have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q16 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                   have q17 := Cash.Proof.hadd _ _ _ _ _ q9 q14 (Cash.Proof.left0 _ _ _ _ _ q15 q16)
                   have q18 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q4)
                   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                   have q20 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                   have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs _ _ _ _)
                   have q23 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q17 q9 q22
                   have q24 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q24
                   have q26 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q27 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) (Cash.Proof.normNeg _ _ _ q25 q26) q27
                   have q29 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 qi1)
                   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right q29))
                   have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q25 (@Cash.Proof.aj _ _ _ _)) (And.left q29)
                   have q32 := Cash.Proof.preB (|qi1|) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                   have q34 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q4)
                   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                   have q36 := Cash.Proof.mulR _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj _ _ _ _)
                   have q37 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q4)
                   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                   have q39 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
                   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
                   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q38 q40 (@Cash.Proof.ajs _ _ _ _)
                   have q42 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |qi1| 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
                   have q43 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 q4) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azr _ _ _)
                   have q45 := Cash.Proof.hmul _ _ _ _ _ q30 q31 (Cash.Proof.mulL _ _ _ _ _ _ q36 q41 q44)
                   have q46 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1)
                   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                   have q48 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a)
                   have q49 := @Cash.Proof.epsR (Scale.R g) q3 (Cash.Proof.pre a 2 Cash.Proof.eps)
                   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                   have q51 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q48 q21) (@Cash.Proof.normOne (Scale.R g) q3) q50
                   have q52 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q53 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 2 Cash.Proof.eps))
                   have q54 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q46 q47) (Cash.Proof.normNeg _ _ _ q51 q52) q53
                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                   have q58 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q4)
                   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                   have q60 := Cash.Proof.mulR _ _ _ _ _ _ q57 q59 (@Cash.Proof.aj _ _ _ _)
                   have q63 := fun (q1 : ¬qi1 ^ 2 ≤ a ^ 2 * 1) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q45 q55
                     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                     have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q56 (Cash.Proof.hmul _ _ _ _ _ q14 q9 q60) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q62 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q61 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q52 (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
                     (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q62 :)
                   exact Classical.byContradiction q63)

theorem box.tail_zero {a b c : g.R} (h : X.box a) (k : Y.box b) (e : a+b+c ≤ 0) :
    X.tail Y c = 0 := by
  rw [tail_eq_zero]
  (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → |y| ≤ b → x + c ≤ y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q7 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : |q3| ≤ a) (q6 : |q4| ≤ b) => q0 _ _ q5 q6
      have q8 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ X _ a q1) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
      have q9 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ Y _ b q2) k) q8
      exact Iff.mpr (Joint.rep_le _ (Joint.rep_shift _ c q1) q2) q9); intro _ _ _ _); 
                      (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2 qi3 qi4
                       have q2 := @Scale.instIsStrictOrderedRingR g
                       let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                       let q4 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                       have q5 := @Cash.Proof.cLeaf (Scale.R g) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q5
                       have q7 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) q6 q7
                       have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 qi3
                       have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi2) q10
                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 c _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normAtom _ _ c) (@Cash.Proof.ajs _ _ _ _)) q11 (@Cash.Proof.aj _ _ _ _)
                       have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd _ _ a b _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) q3 c)
                         (@Cash.Proof.ajs _ _ _ _)
                       have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre c 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q16 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q17 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                       have q19 := Cash.Proof.both _ _ _ _ _ _ _ q15 q18 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                       have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q14 q19) (@Cash.Proof.azl _ _ _)
                       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 e
                       have q22 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 qi1)
                       have q23 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 qi1) q23
                       let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                       have q26 := @Cash.Proof.aj (Scale.R g) q3 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                       have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi1|)) q24 q26
                       have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left q22)
                       have q29 := And.right (@Cash.Rules.abs_rule (Scale.R g) q3 qi2)
                       have q30 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                       have q32 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |qi2| 1 Cash.Proof.eps)) q31
                       have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi2|)) (Cash.Proof.normNeg _ _ _ q11 q30) q32
                       have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (And.left (And.right q29))
                       have q35 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre |qi2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (|qi2|)) q35
                       have q37 := @Cash.Proof.ajs (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |qi2| 1 Cash.Proof.eps))
                       have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 b) q36 q37
                       have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 qi4
                       have q40 := Cash.Proof.hadd _ _ _ _ _ q34 q39 (@Cash.Proof.left1 _ _ q31 _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q35 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q31 _))
                       have q41 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q28 q40 (@Cash.Proof.aj _ _ _ _)
                       let q42 := Cash.Proof.node q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                       have q43 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) q42
                       have q44 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q45 := Cash.Proof.right1 _ _ _ _ _ q44 (@Cash.Proof.azr (Scale.R g) q3 q31)
                       let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                       have q47 := Cash.Proof.left1 _ _ _ _ _ q45 (@Cash.Proof.aj (Scale.R g) q3 q46 q31)
                       have q48 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps)) q42) (Cash.Proof.node q46 q31)
                       have q49 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q21 q41 (Cash.Proof.both _ _ _ _ _ _ _ q43 q47 q48)
                       have q50 := Cash.Proof.right1 _ _ _ _ _ q23 (@Cash.Proof.azr (Scale.R g) q3 q25)
                       have q51 := Cash.Proof.both _ _ _ _ _ _ _ q15 q50 (@Cash.Proof.azl (Scale.R g) q3 q25)
                       have q52 := Cash.Proof.right1 _ _ _ _ _ q30 (@Cash.Proof.azr (Scale.R g) q3 q46)
                       have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj (Scale.R g) q3 q25 q46)
                       have q55 := @Cash.Proof.cLeaf (Scale.R g) q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q56 := Cash.Proof.both _ _ _ _ _ _ _ q55 q16 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                       have q58 := fun (q1 : ¬qi1 + c ≤ qi2) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q13 q49 q53 :);
                         have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q54 q56 :); (Cash.Proof.hfalse q57 :)
                       exact Classical.byContradiction q58)

theorem box.d_sq_le {a b : g.R} (h : X.box a) (k : Y.box b) :
    X.d Y ^ 2 ≤ (a+b) * X.d₁ Y := by (suffices q0 : ∀ (x y : Scale.R g), |x| ≤ a → |y| ≤ b → (x - y) ^ 2 ≤ (a + b) * |x - y| from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
                                         have q7 := fun (q3 : Scale.R g) (q4 : Scale.R g) (q5 : |q3| ≤ a) (q6 : |q4| ≤ b) => q0 _ _ q5 q6
                                         have q8 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ X _ a q1) h) (@Joint.last _ A V X Y (joint X Y) _ q7)
                                         have q9 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box g A V X Y _ Y _ b q2) k) q8
                                         exact Joint.stat_le _ (Joint.stat_d _ q1 q2) (Joint.stat_mul _ (a + b) (Joint.stat_d₁ _ q1 q2)) q9); intro _ _ _ _); 
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 qi3 qi4
                                                          let q2 := |qi1 - qi2|
                                                          have q3 := @Scale.instIsStrictOrderedRingR g
                                                          let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                          let q5 := Cash.Proof.pre |qi2| 1 Cash.Proof.eps
                                                          have q6 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|qi2|)) q6
                                                          let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                          have q9 := @Cash.Proof.ajs (Scale.R g) q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                          have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 b) q7 q9
                                                          have q11 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q10 qi4
                                                          let q12 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                                                          have q13 := @Cash.Proof.cLeaf (Scale.R g) q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q14 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                                                          have q15 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q16 := Cash.Proof.both _ _ _ _ _ _ _ q13 q15 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ qi2 _ _ (@Cash.Proof.normAtom _ _ qi2)
                                                            (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q16
                                                          have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q17 (@Cash.Proof.aj _ _ _ _)
                                                          have q19 := And.right (@Cash.Rules.abs_rule (Scale.R g) q4 (qi1 - qi2))
                                                          have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (And.left q19)
                                                          let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                          have q22 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q21)
                                                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                          have q24 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q5)
                                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                                          let q26 := Cash.Proof.pre q2 1 q5
                                                          let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                                          let q28 := Cash.Proof.pre b 1 q21
                                                          let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                          have q30 := Cash.Proof.mulL _ _ _ _ _ _ q25 q23 (@Cash.Proof.ajs (Scale.R g) q4 q27 q29)
                                                          have q31 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q12)
                                                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                                                          have q33 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
                                                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                          have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs _ _ _ _)
                                                          have q36 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q5)
                                                          have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                          have q38 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q5)
                                                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                                                          have q40 := Cash.Proof.mulR _ _ _ _ _ _ q37 q39 (@Cash.Proof.aj _ _ _ _)
                                                          let q41 := Cash.Proof.pre qi1 1 q5
                                                          let q42 := Cash.Proof.pre qi2 1 q5
                                                          let q43 := Cash.Proof.pre b 1 q14
                                                          let q44 := Cash.Proof.pre b 1 q12
                                                          have q45 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (Cash.Proof.leaf ⟨0, 1, 0⟩ q42)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
                                                            (Cash.Proof.leaf ⟨0, 1, 0⟩ q44))
                                                          have q46 := Cash.Proof.mulR _ _ _ _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q40 q35 q45) (@Cash.Proof.aj _ _ _ _)
                                                          have q47 := And.right (@Cash.Rules.abs_rule (Scale.R g) q4 qi2)
                                                          have q48 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi2) q48
                                                          have q50 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                          have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|qi2|)) q49 q50
                                                          have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 (And.left q47)
                                                          have q53 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q5)
                                                          have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                                                          have q55 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
                                                          have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q55 rfl
                                                          let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                                          let q58 := Cash.Proof.pre q2 1 q14
                                                          let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                                                          have q60 := Cash.Proof.mulR _ _ _ _ _ _ q54 q56 (@Cash.Proof.aj (Scale.R g) q4 q57 q59)
                                                          have q61 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
                                                          have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                          have q63 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                                          have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
                                                          have q65 := Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj _ _ _ _)
                                                          have q66 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q5)
                                                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                                                          have q68 := Cash.Proof.preL qi2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q5)
                                                          have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                                          have q70 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj _ _ _ _)
                                                          let q71 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
                                                          let q72 := Cash.Proof.pre qi1 1 q14
                                                          let q73 := Cash.Proof.pre qi2 2 Cash.Proof.eps
                                                          let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
                                                          have q75 := @Cash.Proof.ajs (Scale.R g) q4 q71 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) q74)
                                                          have q76 := Cash.Proof.mulL _ _ _ _ _ _ q60 (Cash.Proof.mulR _ _ _ _ _ _ q70 q65 q75) (@Cash.Proof.both _ _ q57 q59 _ q71 _ _ _ (@Cash.Proof.aj _ _ q57 _)
                                                            (@Cash.Proof.ajs _ _ q59 q71) (@Cash.Proof.aj _ _ _ _))
                                                          have q77 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q14)
                                                          have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 rfl
                                                          have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                          have q80 := Cash.Proof.mulR _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj _ _ _ _)
                                                          have q81 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
                                                          have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                          have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q61 rfl
                                                          have q84 := Cash.Proof.mulR _ _ _ _ _ _ q82 q83 (@Cash.Proof.ajs _ _ _ _)
                                                          have q85 := @Cash.Proof.aLeaf (Scale.R g) q4 q72 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          let q86 := Cash.Proof.pre qi1 2 Cash.Proof.eps
                                                          let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
                                                          have q88 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q87
                                                          have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.aj _ _ _ _)
                                                          have q90 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom _ _ qi1) q49 (@Cash.Proof.aj _ _ _ _)))
                                                            (Cash.Proof.mulL _ _ _ _ _ _ q84 q80 q89)
                                                          let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                          have q92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) (@Cash.Proof.normAtom (Scale.R g) q4 b) (@Cash.Proof.ajs (Scale.R g) q4 q91 q8)
                                                          have q93 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q21)
                                                          have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                                          have q95 := Cash.Proof.mulL _ _ _ _ _ _ q23 q94 (@Cash.Proof.aj _ _ q29 _)
                                                          have q96 := Cash.Proof.normMul _ _ _ _ _ q92 (@Cash.Proof.normAtom (Scale.R g) q4 q2) q95
                                                          have q97 := @Cash.Proof.cLeaf (Scale.R g) q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q98 := Cash.Proof.pre a 1 q21
                                                          have q99 := @Cash.Proof.cLeaf (Scale.R g) q4 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q100 := Cash.Proof.both _ _ _ _ _ _ _ q97 q99 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q101 := Cash.Proof.normSub _ _ _ _ _ q90 (Cash.Proof.normNeg _ _ _ q96 q100) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                                                          have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q28) rfl
                                                          have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q72) rfl
                                                          have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q86) rfl
                                                          have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q73) rfl
                                                          let q107 := Cash.Proof.leaf ⟨2, 0, 0⟩ q86
                                                          have q108 := @Cash.Proof.aj (Scale.R g) q4 q107 (Cash.Proof.leaf ⟨2, 0, 0⟩ q73)
                                                          have q109 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ q72) (Cash.Proof.node q107 (Cash.Proof.leaf ⟨2, 0, 0⟩ q73))
                                                          have q110 := Cash.Proof.mulL _ _ _ _ _ _ q104 (Cash.Proof.mulL _ _ _ _ _ _ q105 q106 q108) q109
                                                          have q111 := Cash.Proof.mulL _ _ _ _ _ _ q103 q110 (@Cash.Proof.aj _ _ _ _)
                                                          have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q98) rfl
                                                          have q113 := Cash.Proof.mulL _ _ _ _ _ _ q111 q112 (@Cash.Proof.aj _ _ _ _)
                                                          have q115 := @Cash.Proof.aLeaf (Scale.R g) q4 q72 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                                                          have q116 := @Cash.Proof.aLeaf (Scale.R g) q4 q73 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q117 := Cash.Proof.right1 _ _ _ _ _ q116 (@Cash.Proof.aj (Scale.R g) q4 q107 q87)
                                                          let q118 := Cash.Proof.node q107 q87
                                                          have q119 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ q72) q118
                                                          let q120 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q72) q118
                                                          have q121 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q115 q117 q119) (@Cash.Proof.aj (Scale.R g) q4 q57 q120)
                                                          let q122 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
                                                          let q123 := Cash.Proof.node q57 q120
                                                          have q124 := Cash.Proof.right1 _ _ _ _ _ q121 (@Cash.Proof.aj (Scale.R g) q4 q122 q123)
                                                          let q125 := Cash.Proof.leaf ⟨0, 2, 0⟩ q98
                                                          let q126 := Cash.Proof.node q59 q125
                                                          have q127 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q59 q125) (@Cash.Proof.aj (Scale.R g) q4 q71 q126)
                                                          have q128 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q122 q123) (Cash.Proof.node q71 q126)
                                                          have q130 := And.right (@Cash.Rules.abs_rule (Scale.R g) q4 qi1)
                                                          have q131 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ qi1 _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ qi1 _ _
                                                            (@Cash.Proof.normAtom _ _ qi1) q13) (@Cash.Proof.aj _ _ _ _)) (And.left q130)
                                                          have q132 := Cash.Proof.hadd _ _ _ _ _ q131 q11 (@Cash.Proof.ajs _ _ _ _)
                                                          let q133 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                                                          have q134 := @Cash.Proof.cLeaf (Scale.R g) q4 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q135 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|qi1|)) q134
                                                          have q136 := @Cash.Proof.ajs (Scale.R g) q4 q91 (Cash.Proof.leaf ⟨0, 1, 0⟩ q133)
                                                          have q137 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 a) q135 q136
                                                          have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q137 qi3
                                                          have q139 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|qi2|)) (@Cash.Proof.normNeg _ _ _ _ _ q49 q15)
                                                            (@Cash.Proof.aj _ _ _ _)) (And.left (And.right q47))
                                                          have q140 := Cash.Proof.hadd _ _ _ _ _ q138 q139 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q91 _ _ _ (@Cash.Proof.aj _ _ q91 _) (@Cash.Proof.aj _ _ _ _))
                                                            (@Cash.Proof.aj _ _ _ _))
                                                          have q141 := @Cash.Proof.cLeaf (Scale.R g) q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q142 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.azl (Scale.R g) q4 q8)
                                                          have q143 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                                          let q144 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                                          have q145 := Cash.Proof.right1 _ _ _ _ _ q143 (@Cash.Proof.aj (Scale.R g) q4 q91 q144)
                                                          let q146 := Cash.Proof.node q91 q144
                                                          have q147 := Cash.Proof.both _ _ _ _ _ _ _ q134 q145 (@Cash.Proof.azl (Scale.R g) q4 q146)
                                                          have q148 := Cash.Proof.both _ _ _ _ _ _ _ q142 q147 (@Cash.Proof.aj (Scale.R g) q4 q8 q146)
                                                          have q149 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q132 q140 q148
                                                          have q150 := @Cash.Proof.cLeaf (Scale.R g) q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q151 := Cash.Proof.both _ _ _ _ _ _ _ q150 q48 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q152 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14))
                                                          have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) (Cash.Proof.normNeg _ _ _ q17 q151) q152
                                                          have q154 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q153 (And.left (And.right q19))
                                                          have q155 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q12)
                                                          have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q155 rfl
                                                          have q157 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q14)
                                                          have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
                                                          have q159 := Cash.Proof.mulL _ _ _ _ _ _ q156 q158 (@Cash.Proof.aj _ _ _ _)
                                                          have q160 := Cash.Proof.mulL _ _ _ _ _ _ q94 q159 (@Cash.Proof.ajs _ _ _ _)
                                                          have q161 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q12)
                                                          have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
                                                          have q163 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
                                                          have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q163 rfl
                                                          have q165 := Cash.Proof.mulR _ _ _ _ _ _ q162 q164 (@Cash.Proof.aj _ _ _ _)
                                                          have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                                                          have q167 := Cash.Proof.mulR _ _ _ _ _ _ q166 q62 (@Cash.Proof.ajs _ _ _ _)
                                                          have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                                          have q169 := Cash.Proof.mulR _ _ _ _ _ _ q168 q64 (@Cash.Proof.aj _ _ _ q74)
                                                          have q170 := @Cash.Proof.aLeaf (Scale.R g) q4 q72 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                          let q171 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                                                          have q172 := Cash.Proof.both _ _ _ _ _ _ _ q170 (@Cash.Proof.aj (Scale.R g) q4 q171 q74) (@Cash.Proof.aj _ _ _ _)
                                                          let q173 := Cash.Proof.pre a 1 q12
                                                          let q174 := Cash.Proof.pre a 1 q14
                                                          let q175 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q173) (Cash.Proof.leaf ⟨0, 1, 0⟩ q174)
                                                          let q176 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q72) (Cash.Proof.node q171 q74)
                                                          have q177 := Cash.Proof.mulL _ _ _ _ _ _ q165 (Cash.Proof.mulL _ _ _ _ _ _ q167 q169 q172) (@Cash.Proof.ajs (Scale.R g) q4 q175 q176)
                                                          have q178 := Cash.Proof.mulR _ _ _ _ _ _ q160 q177 (@Cash.Proof.ajs _ _ _ _)
                                                          have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                          have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                                          have q181 := Cash.Proof.mulR _ _ _ _ _ _ q179 q180 (@Cash.Proof.ajs _ _ _ _)
                                                          let q182 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                                                          have q183 := Cash.Proof.mulR _ _ _ _ _ _ q23 q181 (@Cash.Proof.aj (Scale.R g) q4 q29 q182)
                                                          let q184 := Cash.Proof.node q176 q175
                                                          let q185 := Cash.Proof.pre q2 1 q12
                                                          let q186 := Cash.Proof.leaf ⟨0, 1, 0⟩ q185
                                                          let q187 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                                          let q188 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                                                          let q189 := Cash.Proof.node (Cash.Proof.node q186 q187) q188
                                                          have q190 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q29 q184) (Cash.Proof.node q182 q189)
                                                          have q191 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q29 q184) (@Cash.Proof.aj (Scale.R g) q4 q182 q189) q190
                                                          have q192 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q149 q154 (Cash.Proof.mulL _ _ _ _ _ _ q183 q178 q191)
                                                          have q193 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q133)
                                                          have q194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q193 rfl
                                                          let q195 := Cash.Proof.pre q2 1 q133
                                                          have q196 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q195) q188
                                                          have q197 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q133)
                                                          have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q197 rfl
                                                          have q199 := Cash.Proof.preR qi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q133)
                                                          have q200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q199 rfl
                                                          have q201 := Cash.Proof.mulR _ _ _ _ _ _ q198 q200 (@Cash.Proof.aj _ _ _ _)
                                                          have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 rfl
                                                          have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
                                                          have q204 := Cash.Proof.mulR _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj _ _ _ _)
                                                          let q205 := Cash.Proof.pre qi1 1 q133
                                                          let q206 := Cash.Proof.pre qi2 1 q133
                                                          let q207 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q173) (Cash.Proof.leaf ⟨1, 0, 0⟩ q174)
                                                          have q208 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q205) (Cash.Proof.leaf ⟨0, 1, 0⟩ q206)) q207
                                                          have q209 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q194 q94 q196) (Cash.Proof.mulL _ _ _ _ _ _ q201 q204 q208) (@Cash.Proof.ajs _ _ _ _)
                                                          have q210 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 qi1) q13
                                                          have q211 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
                                                          have q212 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (|qi1|)) (Cash.Proof.normNeg _ _ _ q210 q150) q211
                                                          have q213 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q212 (And.left (And.right q130))
                                                          have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
                                                          have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
                                                          let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ q195
                                                          let q217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q185
                                                          have q218 := Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@Cash.Proof.ajs (Scale.R g) q4 q216 q217)
                                                          have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q197 rfl
                                                          have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
                                                          have q221 := Cash.Proof.mulR _ _ _ _ _ _ q219 q220 (@Cash.Proof.aj _ _ _ _)
                                                          have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                                                          have q223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                          have q224 := Cash.Proof.mulR _ _ _ _ _ _ q222 q223 (@Cash.Proof.ajs _ _ q171 _)
                                                          let q225 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q205) (Cash.Proof.leaf ⟨1, 0, 0⟩ q206)
                                                          let q226 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) q171
                                                          have q227 := Cash.Proof.mulL _ _ _ _ _ _ q221 q224 (@Cash.Proof.aj (Scale.R g) q4 q225 q226)
                                                          have q228 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q217 q216) (Cash.Proof.node q225 q226)
                                                          have q229 := Cash.Proof.hmul _ _ _ _ _ q213 q20 (Cash.Proof.mulR _ _ _ _ _ _ q218 q227 q228)
                                                          have q230 := @Cash.Proof.cLeaf (Scale.R g) q4 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q231 := @Cash.Proof.cLeaf (Scale.R g) q4 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q232 := Cash.Proof.both _ _ _ _ _ _ _ q230 q231 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          let q233 := Cash.Proof.node q226 q207
                                                          have q234 := Cash.Proof.both _ _ _ _ _ _ _ q232 (@Cash.Proof.ajs (Scale.R g) q4 q207 q226) (@Cash.Proof.azl (Scale.R g) q4 q233)
                                                          have q235 := @Cash.Proof.cLeaf (Scale.R g) q4 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q236 := Cash.Proof.node q217 q188
                                                          have q237 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q188 q217) q235 (@Cash.Proof.azr (Scale.R g) q4 q236)
                                                          have q238 := Cash.Proof.both _ _ _ _ _ _ _ q234 q237 (@Cash.Proof.aj (Scale.R g) q4 q233 q236)
                                                          have q239 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q138 q20 q209) q229 q238
                                                          have q240 := @Cash.Proof.aLeaf (Scale.R g) q4 q72 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                          have q241 := @Cash.Proof.aLeaf (Scale.R g) q4 q86 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          have q242 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q86) q74
                                                          let q243 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q86) q74
                                                          have q244 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨3, 0, 0⟩ q72) q243
                                                          have q245 := Cash.Proof.both _ _ _ _ _ _ _ q240 (Cash.Proof.left0 _ _ _ _ _ q241 q242) q244
                                                          have q246 := @Cash.Proof.cLeaf (Scale.R g) q4 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q247 := @Cash.Proof.cLeaf (Scale.R g) q4 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q248 := Cash.Proof.both _ _ _ _ _ _ _ q246 q247 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          let q249 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q72) q243
                                                          have q250 := Cash.Proof.both _ _ _ _ _ _ _ q245 q248 (@Cash.Proof.azr (Scale.R g) q4 q249)
                                                          have q251 := @Cash.Proof.left1 (Scale.R g) _ q29 q184 q233 q249 (Cash.Proof.node q29 q249) q250 (@Cash.Proof.aj (Scale.R g) q4 q29 q249)
                                                          have q252 := @Cash.Proof.cLeaf (Scale.R g) q4 q185 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q253 := @Cash.Proof.left0 (Scale.R g) _ q186 q187 q217 Cash.Proof.z q187 q252 (@Cash.Proof.azl (Scale.R g) q4 q187)
                                                          have q254 := @Cash.Proof.aLeaf (Scale.R g) q4 q98 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                          let q255 := Cash.Proof.leaf ⟨2, 0, 0⟩ q98
                                                          have q256 := Cash.Proof.both _ _ _ _ _ _ _ q253 q254 (@Cash.Proof.aj (Scale.R g) q4 q187 q255)
                                                          have q257 := @Cash.Proof.aj (Scale.R g) q4 q182 (Cash.Proof.node q187 q255)
                                                          have q258 := Cash.Proof.both _ _ _ _ _ _ _ q251 (Cash.Proof.left1 _ _ _ _ _ q256 q257) (@Cash.Proof.aj _ _ _ _)
                                                          have q259 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q192 q239 q258
                                                          have q260 := @Cash.Proof.aLeaf (Scale.R g) q4 q28 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q261 := @Cash.Proof.cLeaf (Scale.R g) q4 q72 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                          have q262 := @Cash.Proof.cLeaf (Scale.R g) q4 q86 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          have q263 := @Cash.Proof.cLeaf (Scale.R g) q4 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q264 := Cash.Proof.both _ _ _ _ _ _ _ q262 q263 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q265 := Cash.Proof.both _ _ _ _ _ _ _ q261 q264 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q266 := Cash.Proof.left1 _ _ _ _ _ q265 (@Cash.Proof.azr (Scale.R g) q4 q57)
                                                          have q267 := Cash.Proof.both _ _ _ _ _ _ _ q260 q266 (@Cash.Proof.aj _ _ _ q57)
                                                          have q268 := @Cash.Proof.cLeaf (Scale.R g) q4 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q269 := @Cash.Proof.cLeaf (Scale.R g) q4 q98 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                          have q270 := Cash.Proof.both _ _ _ _ _ _ _ q268 q269 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          let q271 := Cash.Proof.node q71 q182
                                                          have q272 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q71 q182) q270 (@Cash.Proof.azr (Scale.R g) q4 q271)
                                                          let q273 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                          have q274 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q273 q57) q271
                                                          have q276 := @Cash.Proof.cLeaf (Scale.R g) q4 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q277 := @Cash.Proof.both (Scale.R g) _ q29 q27 q273 q57 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q276 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q278 := @Cash.Proof.cLeaf (Scale.R g) q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q279 := @Cash.Proof.cLeaf (Scale.R g) q4 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q280 := Cash.Proof.both _ _ _ _ _ _ _ q278 q279 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q281 := @Cash.Proof.cLeaf (Scale.R g) q4 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q282 := @Cash.Proof.cLeaf (Scale.R g) q4 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q283 := Cash.Proof.both _ _ _ _ _ _ _ q281 q282 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q284 := Cash.Proof.both _ _ _ _ _ _ _ q280 q283 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q285 := Cash.Proof.both _ _ _ _ _ _ _ q277 q284 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
                                                          have q287 := fun (q1 : ¬(qi1 - qi2) ^ 2 ≤ (a + b) * q2) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (Cash.Proof.negLE _ _ _ q1) :);
                                                            have q114 := (Cash.Proof.hmul _ _ _ _ _ q102 (@Cash.Proof.hpos (Scale.R g) q4 (⟨2, 0, 0⟩) rfl) q113 :); have q129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
                                                            (Cash.Proof.hmul _ _ _ _ _ q20 q52 q76) q114 (Cash.Proof.both _ _ _ _ _ _ _ q124 q127 q128) :); have q275 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q129 q259
                                                            (Cash.Proof.both _ _ _ _ _ _ _ q267 q272 q274) :); have q286 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q11 q20 q46) q275 q285 :);
                                                            (Cash.Proof.hfalse q286 :)
                                                          exact Classical.byContradiction q287)

theorem subsingleton_of_mass_zero (h : V.mass = 0) : Subsingleton V.Pt := by
  constructor
  intro X Y
  (focus (suffices q00 : ((Scale.R g) → (Scale.R g) → @LE.le (Scale.R g) _ 0 1) ∧ (∀ (x7 : Scale.R g), ∀ (x8 : Scale.R g), (@Eq (Scale.R g) 1 0) → x7 = x8) from (by
      obtain ⟨q0, q01⟩ := q00
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
      have q7 := Joint.scalarEq _ q3 (@Joint.stat_zero g A V X Y (joint X Y)) h (@Joint.last _ A V X Y (joint X Y) _ q6)
      have q11 := fun (q8 : Scale.R g) (q9 : Scale.R g) (q10 : @Eq (Scale.R g) 1 0) => q01 q8 q9 q10
      have q12 := Joint.peel _ _ q7 (@Joint.last _ A V X Y (joint X Y) _ q11)
      exact Iff.mpr (Joint.rep_eq _ q1 q2) q12); refine ⟨?_, ?_⟩; intro _ _; rotate_left; intro _ _ _; rotate_left)) <;> 
                       (first
                        | (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Scale.instIsStrictOrderedRingR g
                           let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                           have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q4
                           have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                           have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q11 := fun (q1 : @Not (@LE.le (Scale.R g) _ 0 1)) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos
                             (Scale.R g) q3 (⟨1, 0, 0⟩) rfl) q9 :); (Cash.Proof.hfalse q10 :)
                           exact Classical.byContradiction q11)
                        | (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 qi3
                           have q2 := @Scale.instIsStrictOrderedRingR g
                           let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                           have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q4
                           have q6 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) q5 q6
                           have q8 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q7 qi3
                           have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q10 := Cash.Proof.hadd _ _ _ _ _ q8 (@Cash.Proof.hpos (Scale.R g) q3 (⟨1, 0, 0⟩) rfl) q9
                           exact Classical.byContradiction (fun (q1 : ¬qi1 = qi2) => Cash.Proof.hfalse q10)))

end Pt
end OAI.NumberTheory.RankCircuits.Arena
