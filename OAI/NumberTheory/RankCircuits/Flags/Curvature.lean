-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Planes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt

variable (X Y Z W : V.Pt)

theorem d_shift_sq (a : g.R) :
    (X.shift a).d Y ^ 2 = X.d Y ^ 2 + 2*a*(X.tr-Y.tr) + a^2 * V.mass := by
  (suffices q0 : ∀ (x y : Scale.R g), (x + a - y) ^ 2 = (x - y) ^ 2 + 2 * a * (x - y) + a ^ 2 * 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_sub _ (Joint.stat_tr _ q1) (Joint.stat_tr _ q2)
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q5 := Joint.stat_add _ (Joint.stat_d _ q1 q2) (Joint.stat_mul _ (2 * a) q3)
      have q6 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q7 := Joint.stat_add _ q5 (Joint.stat_mul _ (a ^ 2) q6)
      have q10 := fun (q8 : Scale.R g) (q9 : Scale.R g) => q0 q8 q9
      exact Joint.stat_eq _ (Joint.stat_d _ (Joint.rep_shift _ a q1) q2) q7 (@Joint.last _ A V X Y (joint X Y) _ q10)); intro _ _)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := (qi1 + a - qi2) ^ 2
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := (qi1 - qi2) ^ 2 + 2 * a * (qi1 - qi2) + a ^ 2 * 1
   have q6 := @Scale.instIsStrictOrderedRingR g
   let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   let q8 := Cash.Proof.pre qi2 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q9
   have q11 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q10 q11
   have q13 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q8)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.aj _ _ _ _)
   have q18 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q20 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs _ _ _ _)
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)
   let q25 := Cash.Proof.pre qi1 1 q8
   have q26 := @Cash.Proof.aLeaf (Scale.R g) q7 q25 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q27 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q23 q24) q26 (@Cash.Proof.aj _ _ _ _)
   have q28 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q7 _ _ q12) (Cash.Proof.mulL _ _ _ _ _ _ q17 q22 q27)
   have q29 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) (@Cash.Proof.normAtom (Scale.R g) q7 a) q30
   have q32 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q8)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q32 rfl
   have q34 := @Cash.Proof.epsR (Scale.R g) q7 (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q34) rfl
   have q36 := Cash.Proof.mulR _ _ _ _ _ _ q33 q35 (@Cash.Proof.aj _ _ _ _)
   have q37 := Cash.Proof.normAdd _ _ _ _ _ q28 (Cash.Proof.normMul _ _ _ _ _ q31 q12 q36) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q23 q24 _ _ _ (@Cash.Proof.ajs _ _ q24 _) (@Cash.Proof.aj _ _ q23 _))
     (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q38 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 a)
   have q39 := Cash.Proof.preB a _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := @Cash.Proof.epsR (Scale.R g) q7 (Cash.Proof.pre a 2 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q40) (@Cash.Proof.normOne (Scale.R g) q7) q42
   have q44 := Cash.Proof.normAdd _ _ _ _ _ q37 q43 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q23 _ _ _ _ (@Cash.Proof.aj _ _ q23 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q45 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normSub _ _ _ qi2 _ _ _ (@Cash.Proof.normAdd _ _ qi1 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 a) (@Cash.Proof.ajs _ _ _ _)) q10
     (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)))
   have q46 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q8)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q14 q47 (@Cash.Proof.aj _ _ q23 _)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q49 q40 (@Cash.Proof.ajs _ _ _ _)
   have q51 := @Cash.Proof.aj (Scale.R g) q7 q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 2 Cash.Proof.eps))
   let q52 := Cash.Proof.pre a 1 q8
   have q53 := @Cash.Proof.aLeaf (Scale.R g) q7 q52 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q51 q53 (@Cash.Proof.aj _ _ _ _)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q34) rfl
   have q56 := Cash.Proof.mulL _ _ _ _ _ _ q16 q55 (@Cash.Proof.ajs _ _ _ _)
   let q57 := Cash.Proof.node q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 2 Cash.Proof.eps))
   let q58 := Cash.Proof.leaf ⟨0, 2, 0⟩ q52
   let q59 := Cash.Proof.pre qi1 1 (Cash.Proof.pre a 1 Cash.Proof.eps)
   let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q61 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q57 q58) q60
   have q62 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q54) q56 q61
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q29) rfl
   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q19 q63 (@Cash.Proof.ajs _ _ _ _)
   have q65 := Cash.Proof.mulR _ _ _ _ _ _ q64 q21 (@Cash.Proof.ajs (Scale.R g) q7 q60 q24)
   let q66 := Cash.Proof.node q58 q24
   have q67 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q7 q58 q24) (@Cash.Proof.aj (Scale.R g) q7 q57 q66)
   have q68 := @Cash.Proof.aLeaf (Scale.R g) q7 q59 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q68 q26 (@Cash.Proof.aj _ _ _ _)
   have q70 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.node q57 q66) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 2, 0⟩ q25))
   have q71 := Cash.Proof.mulL _ _ _ _ _ _ q62 q65 (Cash.Proof.both _ _ _ _ _ _ _ q67 q69 q70)
   have q72 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre a 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q75 := @Cash.Proof.cLeaf (Scale.R g) q7 q52 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q74 q77 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q79 := @Cash.Proof.cLeaf (Scale.R g) q7 q59 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf (Scale.R g) q7 q25 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q79 q80 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q78 q81 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
   have q83 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q45 q71) q82
   have q85 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q83 q82) q5
   have q88 := fun (q86 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q4 _ _ _ (Cash.Proof.powDouble _ _ _ _ q45 q71) (@Cash.Proof.normNeg _ _ q4 _ _ q44 q82) q82) q86
   have q90 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q91 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q90
   have q93 := fun (q89 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q92 := (Cash.Proof.hadd _ _ _ _ _ q89 q91 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q92 :)
   have q96 := fun (q1 : ¬q2 = q4) => have q94 := (Or.resolve_left (Or.imp q85 q88 (Cash.Proof.neCases _ _ _ q1)) q93 :); have q95 := (Cash.Proof.hadd _ _ _ _ _ q94 (@Cash.Proof.hz (Scale.R g) q7) (@Cash.Proof.azl
     (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q95 :)
   exact Classical.byContradiction q96)

@[simp] theorem d_shift_shift (a : g.R) : (X.shift a).d (Y.shift a) = X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..)).mp
  (suffices q0 : ∀ (x y : Scale.R g), (x + a - (y + a)) ^ 2 = (x - y) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_d _ (Joint.rep_shift _ a q1) (Joint.rep_shift _ a q2)
      have q6 := fun (q4 : Scale.R g) (q5 : Scale.R g) => q0 q4 q5
      exact Joint.stat_eq _ q3 (Joint.stat_d _ q1 q2) (@Joint.last _ A V X Y (joint X Y) _ q6)); intro _ _); 
            (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             let q2 := (qi1 + a - (qi2 + a)) ^ 2
             let q3 := (qi1 - qi2) ^ 2
             have q5 := @Scale.instIsStrictOrderedRingR g
             let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
             let q7 := Cash.Proof.pre qi2 1 Cash.Proof.eps
             have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q8
             let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
             let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
             have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q9 (@Cash.Proof.ajs (Scale.R g) q6 q10 q11)
             have q13 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
             have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q13 rfl
             have q15 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q7)
             have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
             have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.aj _ _ _ _)
             have q18 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q7)
             have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
             have q20 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
             have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
             have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.ajs _ _ _ _)
             have q23 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
             have q24 := @Cash.Proof.aLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 q7) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
             have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj _ _ _ _)
             have q26 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ q6 _ _ q12) (Cash.Proof.mulL _ _ _ _ _ _ q17 q22 q25)
             have q27 := @Cash.Proof.ajs (Scale.R g) q6 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
             have q28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) (@Cash.Proof.normAtom (Scale.R g) q6 a) q27
             have q29 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q30 := Cash.Proof.both _ _ _ _ _ _ _ q8 q29 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
             have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 a _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2) (@Cash.Proof.normAtom (Scale.R g) q6 a) (@Cash.Proof.aj _ _ _ _)) q30
             have q32 := Cash.Proof.right1 _ _ _ _ _ q29 (@Cash.Proof.azr (Scale.R g) q6 q11)
             have q33 := Cash.Proof.left0 _ _ _ _ _ q32 (@Cash.Proof.aj (Scale.R g) q6 q11 q10)
             have q34 := Cash.Proof.normPowOne _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q31 q33)
             have q35 := Cash.Proof.powDouble _ _ _ _ q34 (Cash.Proof.mulL _ _ _ _ _ _ q17 q22 q25)
             have q36 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q37 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
             have q39 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre qi1 1 q7) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
             have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
             have q41 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q35 q40) q40
             have q42 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q41 q4
             have q45 := fun (q43 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q35 (@Cash.Proof.normNeg _ _ q3 _ _ q26 q40) q40) q43
             have q47 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q48 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q47
             have q50 := fun (q46 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q49 := (Cash.Proof.hadd _ _ _ _ _ q46 q48 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q49 :)
             have q53 := fun (q1 : ¬q2 = q3) => have q51 := (Or.resolve_left (Or.imp q42 q45 (Cash.Proof.neCases _ _ _ q1)) q50 :); have q52 := (Cash.Proof.hadd _ _ _ _ _ q51 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
               (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q52 :)
             exact Classical.byContradiction q53)

@[simp] theorem d_smul (t : g.R) : (t • X).d (t • Y) = max t 0 * X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (mul_nonneg (le_max_right ..) (d_nonneg ..))).mp
  rw [mul_pow]
  (suffices q0 : ∀ (x7 : Scale.R g), ∀ (x8 : Scale.R g), @Eq (Scale.R g) ((max t 0 * x7 - max t 0 * x8) ^ 2) (@HMul.hMul (Scale.R g) (Scale.R g) (Scale.R g) _ (@HPow.hPow (Scale.R g) ℕ (Scale.R g) (@instHPow (Scale.R g) ℕ (@NPow.toPow
     (Scale.R g) Scale.instFieldR.toCommMonoid.toNPow)) (@max (Scale.R g) Scale.instLinearOrderR.toMax t 0) 2) ((x7 - x8) ^ 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_d _ (Joint.rep_smul _ t q1) (Joint.rep_smul _ t q2)
      have q4 := Joint.stat_mul _ (max t 0 ^ 2 :) (Joint.stat_d _ q1 q2)
      have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
      exact Joint.stat_eq _ q3 q4 (@Joint.last _ A V X Y (joint X Y) _ q7)); intro _ _); 
            (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             let q2 := max t 0
             let q3 := (q2 * qi1 - q2 * qi2) ^ 2
             let q4 := max t 0 ^ 2 * (qi1 - qi2) ^ 2
             have q6 := @Scale.instIsStrictOrderedRingR g
             let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
             have q8 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
             have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
             have q10 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q9
             let q11 := Cash.Proof.pre qi2 1 Cash.Proof.eps
             have q12 := @Cash.Proof.cLeaf (Scale.R g) q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q12
             have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q13 q14
             have q16 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
             have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q16 rfl
             have q18 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q7 q11)
             have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
             have q20 := Cash.Proof.mulR _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj _ _ _ _)
             have q21 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q11)
             have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
             have q23 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
             have q25 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs _ _ _ _)
             have q26 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
             let q27 := Cash.Proof.pre qi1 1 q11
             have q28 := @Cash.Proof.aLeaf (Scale.R g) q7 q27 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
             have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.aj _ _ _ _)
             have q30 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q15) (Cash.Proof.mulL _ _ _ _ _ _ q20 q25 q29)
             have q31 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps)
             have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 2 q31) rfl
             have q33 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps)
             have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 2 q33) rfl
             let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 (Cash.Proof.pre qi2 2 Cash.Proof.eps))
             let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 (Cash.Proof.pre qi1 2 Cash.Proof.eps))
             have q37 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs (Scale.R g) q7 q35 q36)
             have q38 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q7 q27)
             have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q38 rfl
             let q40 := Cash.Proof.node q36 q35
             let q41 := Cash.Proof.pre q2 2 q27
             let q42 := Cash.Proof.leaf ⟨0, 2, 0⟩ q41
             have q43 := Cash.Proof.mulR _ _ _ _ _ _ q37 q39 (@Cash.Proof.ajs (Scale.R g) q7 q40 q42)
             have q44 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi1 1 Cash.Proof.eps)
             have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q44) rfl
             have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) (@Cash.Proof.normAtom (Scale.R g) q7 qi1) q45
             have q47 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q7 q11)
             have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
             have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q48
             have q50 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre q2 1 q11) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q51 := Cash.Proof.normSub _ _ _ _ _ q46 (Cash.Proof.normNeg _ _ _ q49 q50) (@Cash.Proof.aj _ _ _ _)
             have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q23) rfl
             have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q21) rfl
             let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
             have q55 := Cash.Proof.mulR _ _ _ _ _ _ q52 q53 (@Cash.Proof.ajs (Scale.R g) q7 q36 q54)
             have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q18) rfl
             have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q16) rfl
             have q58 := Cash.Proof.mulR _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj (Scale.R g) q7 q54 q35)
             have q59 := @Cash.Proof.aLeaf (Scale.R g) q7 q41 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
             have q60 := @Cash.Proof.both (Scale.R g) _ q54 q36 q54 q35 q42 q40 (Cash.Proof.node q42 q40) q59 (@Cash.Proof.aj (Scale.R g) q7 q36 q35) (@Cash.Proof.aj (Scale.R g) q7 q42 q40)
             have q61 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q51) (Cash.Proof.mulL _ _ _ _ _ _ q55 q58 q60)
             have q62 := @Cash.Proof.cLeaf (Scale.R g) q7 q41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
             have q63 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre q2 2 (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q64 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre q2 2 (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q65 := Cash.Proof.both _ _ _ _ _ _ _ q63 q64 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
             have q66 := Cash.Proof.both _ _ _ _ _ _ _ q62 q65 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
             have q67 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q30 q43) (Cash.Proof.normNeg _ _ _ q61 q66) q66
             have q68 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q67 q5
             have q71 := fun (q69 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q3 q4 _ _ _ q61 (@Cash.Proof.normNeg _ _ q4 _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q30 q43) q66) q66) q69
             have q73 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q74 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q73
             have q76 := fun (q72 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q75 := (Cash.Proof.hadd _ _ _ _ _ q72 q74 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q75 :)
             have q79 := fun (q1 : ¬q3 = q4) => have q77 := (Or.resolve_left (Or.imp q68 q71 (Cash.Proof.neCases _ _ _ q1)) q76 :); have q78 := (Cash.Proof.hadd _ _ _ _ _ q77 (@Cash.Proof.hz (Scale.R g) q7) (@Cash.Proof.azl
               (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q78 :)
             exact Classical.byContradiction q79)

@[simp] theorem norm_smul (t : g.R) : (t • X).norm = max t 0 * X.norm := by
  simpa using X.d_smul 0 t

theorem norm_add_sq :
    (X+Y).norm ^ 2 = X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y := by
  (suffices q0 : ∀ (x y : Scale.R g), (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
      exact Joint.stat_eq _ (Joint.stat_norm _ (Joint.rep_add _ q1 q2)) (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.stat_add g _ _ _ _ _ _ _ X Y _ _ _ _ _ (@Joint.stat_norm g A V X Y _ X _ q1)
        (@Joint.stat_norm g A V X Y _ Y _ q2)) (@Joint.stat_mul g _ _ _ _ _ _ _ X Y _ _ _ _ (@Joint.stat_pair g _ _ _ _ _ _ _ X Y _ X _ Y _ q1 q2))) (@Joint.last _ A V X Y (joint X Y) _ q5)); intro _ _); 
            (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             let q2 := (qi1 + qi2) ^ 2
             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q4 := qi1 ^ 2 + qi2 ^ 2 + 2 * (qi1 * qi2)
             have q6 := @Scale.instIsStrictOrderedRingR g
             let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
             have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1)
             have q9 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
             have q11 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi2)
             have q12 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q7 Cash.Proof.eps)
             have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
             have q14 := @Cash.Proof.ajs (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps))
             have q15 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) (Cash.Proof.powDouble _ _ _ _ q11 q13) q14
             have q16 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
             have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qi1 _ _ _ 1 q16) rfl
             have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) q17
             let q19 := Cash.Proof.pre qi1 1 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
             have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q7 q19) rfl
             have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q7 2) q18 q20
             have q22 := Cash.Proof.normAdd _ _ _ _ _ q15 q21 (@Cash.Proof.aj _ _ _ _)
             have q23 := @Cash.Proof.epsR (Scale.R g) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps)
             have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qi1 _ _ _ 1 q23) rfl
             have q25 := Cash.Proof.mulR _ _ _ _ _ _ q13 q24 (@Cash.Proof.aj _ _ _ _)
             have q26 := Cash.Proof.mulR _ _ _ _ _ _ q17 q10 (@Cash.Proof.ajs _ _ _ _)
             have q27 := @Cash.Proof.aj (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 2 Cash.Proof.eps))
             have q28 := @Cash.Proof.aLeaf (Scale.R g) q7 q19 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
             have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj _ _ _ _)
             have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAdd _ _ qi1 qi2 _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 qi1) (@Cash.Proof.normAtom (Scale.R g) q7 qi2) (@Cash.Proof.ajs _ _ _ _)))
               (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q29)
             have q31 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q32 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre qi1 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
             have q34 := @Cash.Proof.cLeaf (Scale.R g) q7 q19 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
             have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
             have q36 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q30 q35) q35
             have q37 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q36 q5
             have q40 := fun (q38 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q4 _ _ _ q30 (@Cash.Proof.normNeg _ _ q4 _ _ q22 q35) q35) q38
             have q42 := @Cash.Proof.mzl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q43 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q7) q42
             have q45 := fun (q41 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q44 := (Cash.Proof.hadd _ _ _ _ _ q41 q43 (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q44 :)
             have q48 := fun (q1 : ¬q2 = q4) => have q46 := (Or.resolve_left (Or.imp q37 q40 (Cash.Proof.neCases _ _ _ q1)) q45 :); have q47 := (Cash.Proof.hadd _ _ _ _ _ q46 (@Cash.Proof.hz (Scale.R g) q7) (@Cash.Proof.azl
               (Scale.R g) q7 Cash.Proof.z) :); (Cash.Proof.hfalse q47 :)
             exact Classical.byContradiction q48)

theorem pair_superadd_right :
    X.pair Y + X.pair Z ≤ X.pair (Y+Z) := by
  simpa only [pair_comm] using Y.pair_superadd Z X

theorem d_add_sq :
    (X+Z).d (Y+W) ^ 2 ≤ X.d Y ^ 2 + Z.d W ^ 2 +
      2 * (X.pair Z + Y.pair W - X.pair W - Y.pair Z) := by
  simp only [d_sq,norm_add_sq]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Y + W
   let q4 := pair (X + Z) q3
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (pair X Y) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q9 := Cash.Proof.pre (pair X W) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ _ _)) q11
   let q13 := Cash.Proof.pre (pair X q3) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @Cash.Proof.ajs (Scale.R g) q6 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q16 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X q3)) q12 (Cash.Proof.right0 _ _ _ _ _ q15 q16)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (@pair_superadd_right g A V X Y W)
   have q19 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm X))
   have q20 := Cash.Proof.preB (norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm Z))
   have q23 := Cash.Proof.preB (norm Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm X) 2 Cash.Proof.eps)
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm Z) 2 Cash.Proof.eps)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q19 q21) (Cash.Proof.powDouble _ _ _ _ q22 q24) (@Cash.Proof.aj (Scale.R g) q6 q25 q26)
   let q28 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q28) rfl
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Z)) q29
   have q31 := Cash.Proof.normAdd _ _ _ _ _ q27 q30 (@Cash.Proof.aj _ _ _ _)
   have q32 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm Y))
   have q33 := Cash.Proof.preB (norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm W))
   have q36 := Cash.Proof.preB (norm W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps)
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm W) 2 Cash.Proof.eps)
   have q40 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q32 q34) (Cash.Proof.powDouble _ _ _ _ q35 q37) (@Cash.Proof.aj (Scale.R g) q6 q38 q39)
   let q41 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q41) rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y W)) q42
   have q44 := Cash.Proof.normAdd _ _ _ _ _ q40 q43 (@Cash.Proof.aj _ _ _ _)
   let q45 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
   let q46 := Cash.Proof.leaf ⟨2, 0, 0⟩ q41
   let q47 := Cash.Proof.node q26 q39
   have q48 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q26 q39) (@Cash.Proof.aj (Scale.R g) q6 q25 q47)
   let q49 := Cash.Proof.node q25 q47
   have q50 := Cash.Proof.right1 _ _ _ _ _ q48 (@Cash.Proof.aj (Scale.R g) q6 q38 q49)
   have q51 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q38 q49) (Cash.Proof.node q46 q45)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 (@Cash.Proof.ajs (Scale.R g) q6 q45 q46) q51
   let q53 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q53) (@Eq.refl Bool true)
   have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 q4) q54
   have q56 := @Cash.Proof.cLeaf (Scale.R g) q6 q53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q57 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q31 q44 q52) (Cash.Proof.normNeg _ _ _ q55 q56) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q46 q45 _ _ _ (@Cash.Proof.ajs _ _ q46 _)
     (@Cash.Proof.aj _ _ _ q45)) (@Cash.Proof.aj _ _ _ _))
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q7) rfl
   have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Y)) q58
   have q60 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q25 q38 _ (Cash.Proof.powDouble _ _ _ _ q19 q21) (Cash.Proof.powDouble _ _ _ _ q32 q34) (@Cash.Proof.ajs _ _ q25 q38)) (Cash.Proof.normNeg _ _ _ q59 q60)
     (@Cash.Proof.left0 _ _ q38 q25 _ _ _ (@Cash.Proof.aj _ _ q38 _) (@Cash.Proof.aj _ _ _ q25))
   have q62 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q22 q24) (Cash.Proof.powDouble _ _ _ _ q35 q37) (@Cash.Proof.aj (Scale.R g) q6 q26 q39)
   let q63 := Cash.Proof.pre (pair Z W) 1 Cash.Proof.eps
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q63) rfl
   have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Z W)) q64
   have q66 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q67 := Cash.Proof.leaf ⟨0, 2, 0⟩ q63
   have q68 := Cash.Proof.normSub _ _ _ _ _ q62 (Cash.Proof.normNeg _ _ _ q65 q66) (@Cash.Proof.ajs (Scale.R g) q6 q47 q67)
   have q69 := Cash.Proof.normAdd _ _ _ _ _ q61 q68 (@Cash.Proof.left1 _ _ _ q25 _ _ _ (@Cash.Proof.right1 _ _ q67 q47 q25 q49 _ (@Cash.Proof.aj (Scale.R g) q6 q25 q47) (@Cash.Proof.aj _ _ q67 q49)) (@Cash.Proof.aj _ _ _ _))
   let q70 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y Z)) q71
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Z)) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y W)) (@Cash.Proof.ajs _ _ _ _))
     (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q10) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) q72 (@Cash.Proof.ajs _ _ _ _)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q70) rfl
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q9) rfl
   have q76 := @Cash.Proof.aj (Scale.R g) q6 q46 (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
   let q77 := Cash.Proof.node q46 (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
   have q78 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q42 q75 q76) q29 (@Cash.Proof.aj (Scale.R g) q6 q77 q45)
   have q79 := Cash.Proof.mulR _ _ _ _ _ _ q74 q78 (@Cash.Proof.aj _ _ _ _)
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) q73 q79
   have q81 := @Cash.Proof.ajs (Scale.R g) q6 q67 (Cash.Proof.leaf ⟨0, 2, 0⟩ q70)
   let q82 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q70) q67
   have q83 := Cash.Proof.left0 _ _ _ _ _ q81 (@Cash.Proof.aj (Scale.R g) q6 q82 q49)
   let q84 := Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
   let q85 := Cash.Proof.node q82 q49
   have q86 := Cash.Proof.left1 _ _ _ _ _ q83 (@Cash.Proof.aj (Scale.R g) q6 q84 q85)
   have q87 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q84 q85) (Cash.Proof.node q77 q45)
   have q88 := Cash.Proof.normAdd _ _ _ _ _ q69 q80 (Cash.Proof.right0 _ _ _ _ _ q86 q87)
   have q89 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q89 q90 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q92 := @Cash.Proof.cLeaf (Scale.R g) q6 q70 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ q92 q93 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q95 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (norm X) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (norm Z) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (norm W) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q94 q99 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q101 := Cash.Proof.both _ _ _ _ _ _ _ q91 q100 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q102 := @Cash.Proof.cLeaf (Scale.R g) q6 q41 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q103 := @Cash.Proof.cLeaf (Scale.R g) q6 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 q103 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q105 := @Cash.Proof.cLeaf (Scale.R g) q6 q28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q101 q106 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q108 := Cash.Proof.leaf ⟨2, 0, 0⟩ q9
   have q109 := Cash.Proof.right0 _ _ _ _ _ q102 (@Cash.Proof.azl (Scale.R g) q6 q108)
   let q110 := Cash.Proof.leaf ⟨0, 2, 0⟩ q53
   have q111 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.aj (Scale.R g) q6 q110 q108)
   let q112 := Cash.Proof.node q110 q108
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q111 q105 (@Cash.Proof.azr (Scale.R g) q6 q112)
   let q114 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   have q115 := Cash.Proof.right0 _ _ _ _ _ q89 (@Cash.Proof.azl (Scale.R g) q6 q114)
   let q116 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q70) (Cash.Proof.leaf ⟨2, 0, 0⟩ q63)
   have q117 := Cash.Proof.right1 _ _ _ _ _ q99 (@Cash.Proof.azr (Scale.R g) q6 q116)
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q115 q117 (@Cash.Proof.aj (Scale.R g) q6 q114 q116)
   have q119 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q114 q116) q112
   have q120 := Cash.Proof.normSub _ _ _ _ _ q57 (Cash.Proof.normNeg _ _ _ q88 q107) (Cash.Proof.both _ _ _ _ _ _ _ q118 q113 q119)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q7) rfl
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q70) rfl
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q63) rfl
   let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q126 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q125
   let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q128 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q125
   have q129 := Cash.Proof.mulL _ _ _ _ _ _ q122 (Cash.Proof.mulL _ _ _ _ _ _ q123 q124 q126) (@Cash.Proof.aj (Scale.R g) q6 q127 q128)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q53) (@Eq.refl Bool true)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q9) rfl
   let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.aj (Scale.R g) q6 q132 q133)
   let q135 := Cash.Proof.node q132 q133
   have q136 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q127 q128) q135
   have q138 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X q3)) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Z q3)) (@Cash.Proof.aj _ _ q14 _)
   have q139 := @Cash.Proof.cLeaf (Scale.R g) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q140 := Cash.Proof.pre (pair Z q3) 1 Cash.Proof.eps
   have q141 := @Cash.Proof.cLeaf (Scale.R g) q6 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q139 q141 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
   let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q146 := Cash.Proof.node q143 q144
   have q147 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q143 q144) (@Cash.Proof.aj (Scale.R g) q6 q145 q146)
   have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q4) (Cash.Proof.normNeg _ _ _ q138 q142) q147
   have q149 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q148 (@pair_superadd g A V X Z q3)
   have q150 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q72 (@Cash.Proof.ajs _ _ _ _)) (@pair_comm g A V Y Z)
   let q151 := Cash.Proof.pre (pair Z Y) 1 Cash.Proof.eps
   let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q151
   let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   let q154 := Cash.Proof.node q152 q145
   have q155 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q152 q145) (@Cash.Proof.aj (Scale.R g) q6 q153 q154)
   have q156 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q153 q154) q146
   have q157 := Cash.Proof.hadd _ _ _ _ _ q150 q149 (Cash.Proof.right0 _ _ _ _ _ q155 q156)
   have q158 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl (Scale.R g) q6 q125)
   let q159 := Cash.Proof.node q125 q154
   have q160 := @Cash.Proof.right0 (Scale.R g) _ q153 q154 q128 q125 q159 q158 (@Cash.Proof.aj (Scale.R g) q6 q125 q154)
   have q161 := Cash.Proof.left1 _ _ _ _ _ q160 (@Cash.Proof.aj (Scale.R g) q6 q127 q159)
   have q162 := @Cash.Proof.cLeaf (Scale.R g) q6 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.left0 (Scale.R g) _ q132 q133 q143 Cash.Proof.z q133 q162 (@Cash.Proof.azl (Scale.R g) q6 q133)
   let q164 := Cash.Proof.node q133 q144
   have q165 := @Cash.Proof.right0 (Scale.R g) _ q143 q144 q135 q133 q164 q163 (@Cash.Proof.aj (Scale.R g) q6 q133 q144)
   have q166 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q127 q159) q164
   have q168 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf (Scale.R g) q6 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := Cash.Proof.both _ _ _ _ _ _ _ q168 q169 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ q152 q125 _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Z W)) (@Cash.Proof.ajs _ _ q152 q125)) q170
   let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q151
   let q173 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q172
   have q174 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q140) q173
   have q175 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair Z q3)) q171 q174
   have q176 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q175 (@pair_superadd_right g A V Z Y W)
   have q177 := @Cash.Proof.left0 (Scale.R g) _ q152 q145 q172 Cash.Proof.z q145 q169 (@Cash.Proof.azl (Scale.R g) q6 q145)
   have q178 := @Cash.Proof.both (Scale.R g) _ q125 q154 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q172 Cash.Proof.z q145 q145 q168 q177 (@Cash.Proof.azl (Scale.R g) q6 q145)
   let q179 := Cash.Proof.node q127 q145
   have q180 := @Cash.Proof.left1 (Scale.R g) _ q127 q159 q173 q145 q179 q178 (@Cash.Proof.aj (Scale.R g) q6 q127 q145)
   have q181 := @Cash.Proof.cLeaf (Scale.R g) q6 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := Cash.Proof.left1 _ _ _ _ _ q181 (@Cash.Proof.azr (Scale.R g) q6 q133)
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q180 q182 (@Cash.Proof.aj (Scale.R g) q6 q179 q133)
   have q186 := fun (q1 : ¬norm X ^ 2 + norm Z ^ 2 + 2 * pair X Z + (norm Y ^ 2 + norm W ^ 2 + 2 * pair Y W) - 2 * q4 ≤ norm X ^ 2 + norm Y ^ 2 - 2 * pair X Y + (norm Z ^ 2 + norm W ^ 2 - 2 * pair Z W) + 2 * (pair X Z + pair Y W - pair X W - pair Y Z)) =>
     have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q120 (@Cash.Proof.negLE _ _ _ _ q1) :); have q137 := (Cash.Proof.hmul _ _ _ _ _ q121 (@Cash.Proof.hpos (Scale.R g) q6 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q129 q134 q136) :); have q167 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q137 q157 (Cash.Proof.both _ _ _ _ _ _ _ q161 q165 q166) :);
     have q184 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q167 q176 q183 :); have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q184 (@Cash.Proof.both _ _ _ _ q179 q133 _ _ _ (@Cash.Proof.both _ _ _ q14 q127 q145 _ _ _
     (@Cash.Proof.cLeaf _ _ q7 _ _ (@Eq.refl Bool true)) q139 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q185 :)
   exact Classical.byContradiction q186)

/-- Cauchy-Schwarz for the quasibilinear difference pairing. -/
theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z ≤ X.d Y * Z.d W := by
  rcases (X.d_nonneg Y).eq_or_lt with h|h
  · rw [(d_eq_zero ..).mp h.symm,d_self]; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Scale.instIsStrictOrderedRingR g
                                           let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                           have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y Z)) q4
                                           have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y W)) q6
                                           have q8 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps))
                                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y Z)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _)) q7
                                             (Cash.Proof.left0 _ _ _ _ _ q6 q8)
                                           have q10 := @Cash.Proof.mzl (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps))
                                           have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) q10
                                           have q12 := Cash.Proof.normNeg _ _ _ q11 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q5 q4) q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q16 := fun (q1 : ¬pair Y Z + pair Y W - pair Y W - pair Y Z ≤ 0 * d Z W) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (@Cash.Proof.negLE _ _ _ _ q1) :);
                                             have q15 := (Cash.Proof.hadd _ _ _ _ _ q14 (@Cash.Proof.hz (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q15 :)
                                           exact Classical.byContradiction q16)
  rcases (Z.d_nonneg W).eq_or_lt with k|k
  · rw [(d_eq_zero ..).mp k.symm,d_self]; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Scale.instIsStrictOrderedRingR g
                                           let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                           have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y W)) q4
                                           have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (pair X W) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair X W)) q6
                                           have q8 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps))
                                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y W)) (@Cash.Proof.ajs _ _ _ _)) q7
                                             (Cash.Proof.left1 _ _ _ _ _ q6 q8)
                                           have q10 := @Cash.Proof.mzr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
                                           have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) (@Cash.Proof.normZero (Scale.R g) q3) q10
                                           have q12 := Cash.Proof.normNeg _ _ _ q11 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q13 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q5 q4) q12 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                           have q16 := fun (q1 : ¬pair X W + pair Y W - pair X W - pair Y W ≤ d X Y * 0) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (@Cash.Proof.negLE _ _ _ _ q1) :);
                                             have q15 := (Cash.Proof.hadd _ _ _ _ _ q14 (@Cash.Proof.hz (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q15 :)
                                           exact Classical.byContradiction q16)
  have f := (sq_nonneg _).trans
    (d_add_sq (Z.d W • X) (Z.d W • Y) (X.d Y • W) (X.d Y • Z))
  simp only [d_smul,pair_smul,smul_pair,max_eq_left h.le,max_eq_left k.le,W.d_comm Z] at f
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q5 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q4 q5
   let q7 := Cash.Proof.pre (d Z W) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) q4 q8
   have q10 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q7)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 h) (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 k) q11
   let q13 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y Z)) q14
   let q16 := Cash.Proof.pre (pair X W) 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf (Scale.R g) q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair X W)) q17
   let q19 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   let q21 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (pair X Z)) (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y W)) (@Cash.Proof.aj (Scale.R g) q3 q20 q22)
   have q24 := @Cash.Proof.aj (Scale.R g) q3 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   let q25 := Cash.Proof.node q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q26 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.aj (Scale.R g) q3 q20 q25)
   have q27 := @Cash.Proof.aj (Scale.R g) q3 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   let q28 := Cash.Proof.node q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q29 := Cash.Proof.left0 _ _ _ _ _ q27 (@Cash.Proof.aj (Scale.R g) q3 q28 q25)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q18 q26) q15 q29
   have q31 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (d X Y) 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) q11) q31
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 1 q7)
   have q34 := @Cash.Proof.aj (Scale.R g) q3 q28 (Cash.Proof.node q33 q25)
   have q35 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q25 q33) q34
   have q37 := Cash.Proof.preL (d Z W) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q19)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q37) (@Eq.refl Bool true)
   have q39 := Cash.Proof.preL (d Z W) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q13)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q39) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q38 q40 (@Cash.Proof.aj _ _ _ _)
   have q42 := Cash.Proof.preB (d Z W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (d X Y) _ _ _ 1 1 q42) rfl
   have q44 := Cash.Proof.preL (d Z W) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q21)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q44) (@Eq.refl Bool true)
   have q46 := Cash.Proof.preL (d Z W) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q16)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q46) (@Eq.refl Bool true)
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q45 q47 (@Cash.Proof.ajs _ _ _ _)
   have q49 := Cash.Proof.mulR _ _ _ _ _ _ q43 q48 (@Cash.Proof.ajs _ _ _ _)
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q41 q49 (@Cash.Proof.ajs _ _ _ _)
   have q52 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q7)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q53
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (d X Y) _ _ _ 1 1 q42) rfl
   have q56 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q54) q55
   let q57 := Cash.Proof.pre (d X Y) 2 (Cash.Proof.pre (d Z W) 2 Cash.Proof.eps)
   have q58 := @Cash.Proof.aLeaf (Scale.R g) q3 q57 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q59 := Cash.Proof.normAdd _ _ _ _ _ q56 (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) (@Cash.Proof.normAtom (Scale.R g) q3
     (d Z W)) q11)) q55) q58
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) (@Cash.Proof.normAtom (Scale.R g) q3 (pair X W)) q60
   have q62 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (d Z W) 1 q16)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q62) (@Eq.refl Bool true)
   have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q61 q63
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y Z)) q65
   have q67 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (d Z W) 1 q13)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q67) (@Eq.refl Bool true)
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q66 q68
   have q70 := Cash.Proof.normAdd _ _ _ _ _ q64 q69 (@Cash.Proof.aj _ _ _ _)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   have q72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) (@Cash.Proof.normAtom (Scale.R g) q3 (pair X Z)) q71
   have q73 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (d Z W) 1 q19)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q73) (@Eq.refl Bool true)
   have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q72 q74
   let q76 := Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 q19)
   have q77 := @Cash.Proof.cLeaf (Scale.R g) q3 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := Cash.Proof.normSub _ _ _ _ _ q70 (Cash.Proof.normNeg _ _ _ q75 q77) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Z W)) (@Cash.Proof.normAtom (Scale.R g) q3 (pair Y W)) q79
   have q81 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (d Z W) 1 q21)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q81) (@Eq.refl Bool true)
   have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q80 q82
   let q84 := Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 q21)
   have q85 := @Cash.Proof.cLeaf (Scale.R g) q3 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q83 q85) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q84) (@Eq.refl Bool true)
   let q88 := Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 q16)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q88) (@Eq.refl Bool true)
   let q90 := Cash.Proof.leaf ⟨2, 0, 0⟩ q88
   let q91 := Cash.Proof.leaf ⟨0, 2, 0⟩ q84
   have q92 := Cash.Proof.mulR _ _ _ _ _ _ q89 q87 (@Cash.Proof.aj (Scale.R g) q3 q90 q91)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q76) (@Eq.refl Bool true)
   let q94 := Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 q13)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q94) (@Eq.refl Bool true)
   let q96 := Cash.Proof.leaf ⟨0, 2, 0⟩ q76
   let q97 := Cash.Proof.leaf ⟨2, 0, 0⟩ q94
   have q98 := Cash.Proof.mulR _ _ _ _ _ _ q93 q95 (@Cash.Proof.aj (Scale.R g) q3 q96 q97)
   have q99 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q90 q91) (Cash.Proof.node q96 q97)
   have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) q86 (Cash.Proof.mulR _ _ _ _ _ _ q92 q98 q99)
   have q101 := Cash.Proof.normAdd _ _ _ _ _ q59 q100 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q102 := Cash.Proof.normSub _ _ _ _ _ q101 q4 (@Cash.Proof.azr _ _ _)
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 f
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q57) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q88) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q84) (@Eq.refl Bool true)
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj (Scale.R g) q3 q107 q108)
   let q110 := Cash.Proof.node q107 q108
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q112 := Cash.Proof.mulL _ _ _ _ _ _ q109 q104 (@Cash.Proof.aj (Scale.R g) q3 q110 q111)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q76) (@Eq.refl Bool true)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q3 q94) (@Eq.refl Bool true)
   let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj (Scale.R g) q3 q115 q116)
   have q118 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q110 q111) (Cash.Proof.node q115 q116)
   have q119 := Cash.Proof.hmul _ _ _ _ _ q103 (@Cash.Proof.hpos (Scale.R g) q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q112 q117 q118)
   have q120 := @Cash.Proof.cLeaf (Scale.R g) q3 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf (Scale.R g) q3 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q122 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) q107 q108 Cash.Proof.z Cash.Proof.z Cash.Proof.z q121 q85 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q122 q120 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q124 := @Cash.Proof.cLeaf (Scale.R g) q3 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (Cash.Proof.leaf ⟨0, 1, 0⟩ q94) q115 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q77 q124 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q123 q125 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q128 := fun (q1 : ¬pair X Z + pair Y W - pair X W - pair Y Z ≤ d X Y * d Z W) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q32 q35) (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q51 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q12 q36 q50 :); have q127 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q51 q119 q126 :); (Cash.Proof.hfalse q127 :)
   exact Classical.byContradiction q128)

theorem d_quad :
    X.d W ^ 2 + Y.d Z ^ 2 ≤ X.d Z ^ 2 + Y.d W ^ 2 + 2 * X.d Y * Z.d W := by
  simp only [d_sq]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q5) rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q6
   let q8 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y Z)) q9
   let q11 := Cash.Proof.pre (pair X W) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair X W)) q12
   let q14 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair X Z)) (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y W)) (@Cash.Proof.aj (Scale.R g) q4 q15 q17)
   have q19 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q15 q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q21 := Cash.Proof.node q20 q17
   have q22 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q17 q20) (@Cash.Proof.aj (Scale.R g) q4 q15 q21)
   have q23 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q15 q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q13 q19) q10 (Cash.Proof.left0 _ _ _ _ _ q22 q23)
   have q25 := @Cash.Proof.cLeaf (Scale.R g) q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q26 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf (Scale.R g) q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q26 q29 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q25 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q32 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q24 q31) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (@pair_diff_cs g A V X Y Z W)
   have q34 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (norm X))
   have q35 := Cash.Proof.preB (norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (norm W))
   have q38 := Cash.Proof.preB (norm W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm X) 2 Cash.Proof.eps)
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm W) 2 Cash.Proof.eps)
   have q42 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q34 q36) (Cash.Proof.powDouble _ _ _ _ q37 q39) (@Cash.Proof.aj (Scale.R g) q4 q40 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q11) rfl
   have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (pair X W)) q43
   have q45 := @Cash.Proof.cLeaf (Scale.R g) q4 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q46 := Cash.Proof.normSub _ _ _ _ _ q42 (Cash.Proof.normNeg _ _ _ q44 q45) (@Cash.Proof.aj _ _ _ _)
   have q47 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (norm Y))
   have q48 := Cash.Proof.preB (norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
   have q50 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (norm Z))
   have q51 := Cash.Proof.preB (norm Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps)
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (norm Z) 2 Cash.Proof.eps)
   have q55 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q47 q49) (Cash.Proof.powDouble _ _ _ _ q50 q52) (@Cash.Proof.ajs (Scale.R g) q4 q53 q54)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q8) rfl
   have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y Z)) q56
   have q58 := @Cash.Proof.cLeaf (Scale.R g) q4 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q59 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q57 q58) (@Cash.Proof.left1 _ _ q54 q53 _ _ _ (@Cash.Proof.ajs _ _ q53 _) (@Cash.Proof.aj _ _ q54 _))
   let q60 := Cash.Proof.node q53 q41
   have q61 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q41 q53) (@Cash.Proof.aj (Scale.R g) q4 q40 q60)
   let q62 := Cash.Proof.leaf ⟨0, 2, 0⟩ q8
   let q63 := Cash.Proof.node q40 q60
   have q64 := Cash.Proof.right1 _ _ _ _ _ q61 (@Cash.Proof.aj (Scale.R g) q4 q62 q63)
   let q65 := Cash.Proof.node q62 q63
   have q66 := Cash.Proof.right1 _ _ _ _ _ q64 (@Cash.Proof.aj (Scale.R g) q4 q54 q65)
   have q67 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q54 q65) (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
   have q68 := Cash.Proof.normAdd _ _ _ _ _ q46 q59 (Cash.Proof.left0 _ _ _ _ _ q66 q67)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q14) rfl
   have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (pair X Z)) q69
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q40 q54 _ (Cash.Proof.powDouble _ _ _ _ q34 q36) (Cash.Proof.powDouble _ _ _ _ q50 q52) (@Cash.Proof.ajs _ _ q40 q54)) (Cash.Proof.normNeg _ _ _ q70 q71)
     (@Cash.Proof.left0 _ _ q54 q40 _ _ _ (@Cash.Proof.aj _ _ q54 _) (@Cash.Proof.aj _ _ _ q40))
   have q73 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q47 q49) (Cash.Proof.powDouble _ _ _ _ q37 q39) (@Cash.Proof.aj (Scale.R g) q4 q53 q41)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q16) rfl
   have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y W)) q74
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q4 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q77 := @Cash.Proof.ajs (Scale.R g) q4 q60 (Cash.Proof.leaf ⟨0, 2, 0⟩ q16)
   have q78 := Cash.Proof.normSub _ _ _ _ _ q73 (Cash.Proof.normNeg _ _ _ q75 q76) q77
   have q79 := Cash.Proof.normAdd _ _ _ _ _ q72 q78 (@Cash.Proof.left1 _ _ _ q40 _ _ _ (@Cash.Proof.right1 _ _ _ q60 q40 q63 _ (@Cash.Proof.aj (Scale.R g) q4 q40 q60) (@Cash.Proof.aj _ _ _ q63)) (@Cash.Proof.aj _ _ _ _))
   have q80 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q80 rfl
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q81
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q5) rfl
   have q84 := Cash.Proof.normMul _ _ _ _ _ q82 (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q83
   have q85 := Cash.Proof.normAdd _ _ _ _ _ q79 q84 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q4 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (norm X) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (norm W) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q87 q90 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q86 q91 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q93 := Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps)
   have q94 := @Cash.Proof.cLeaf (Scale.R g) q4 q93 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q95 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (norm Z) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q94 q97 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q98 q92 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q100 := Cash.Proof.leaf ⟨2, 0, 0⟩ q14
   have q101 := Cash.Proof.right0 _ _ _ _ _ q95 (@Cash.Proof.azl (Scale.R g) q4 q100)
   let q102 := Cash.Proof.leaf ⟨0, 2, 0⟩ q93
   have q103 := Cash.Proof.right1 _ _ _ _ _ q101 (@Cash.Proof.aj (Scale.R g) q4 q102 q100)
   have q104 := @Cash.Proof.aj (Scale.R g) q4 q62 (Cash.Proof.leaf ⟨2, 0, 0⟩ q16)
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q104 q91 (@Cash.Proof.azr _ _ _)
   let q106 := Cash.Proof.node q102 q100
   let q107 := Cash.Proof.node q62 (Cash.Proof.leaf ⟨2, 0, 0⟩ q16)
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ q103 q105 (@Cash.Proof.aj (Scale.R g) q4 q106 q107)
   have q109 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q106 q107) (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
   have q110 := Cash.Proof.normSub _ _ _ _ _ q68 (Cash.Proof.normNeg _ _ _ q85 q99) (Cash.Proof.left0 _ _ _ _ _ q108 q109)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q8) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q16) rfl
   have q114 := Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@Cash.Proof.aj (Scale.R g) q4 q20 q17)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q93) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q14) rfl
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj _ _ _ q15)
   have q118 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) q15) q21
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q11) rfl
   have q120 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q117 q114 q118) q119 (@Cash.Proof.aj _ _ _ _)
   have q122 := @Cash.Proof.cLeaf (Scale.R g) q4 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q9 q122 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q124 := @Cash.Proof.cLeaf (Scale.R g) q4 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.cLeaf (Scale.R g) q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 q125 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q126 q123 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q12 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q130 := fun (q1 : ¬norm X ^ 2 + norm W ^ 2 - 2 * pair X W + (norm Y ^ 2 + norm Z ^ 2 - 2 * pair Y Z) ≤ norm X ^ 2 + norm Z ^ 2 - 2 * pair X Z + (norm Y ^ 2 + norm W ^ 2 - 2 * pair Y W) + 2 * d X Y * d Z W) =>
     have q111 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q110 (@Cash.Proof.negLE _ _ _ _ q1) :); have q121 := (Cash.Proof.hmul _ _ _ _ _ q111 (@Cash.Proof.hpos (Scale.R g) q4 (⟨1, 0, 1⟩) rfl) q120 :);
     have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q121 q128 :); (Cash.Proof.hfalse q129 :)
   exact Classical.byContradiction q130)

theorem d_triangle : X.d Z ≤ X.d Y + Y.d Z := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR g
   let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   let q5 := Cash.Proof.pre (d X Y) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q4 q6
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@d_nonneg g A V X Y)
   let q9 := Cash.Proof.pre (d Y Z) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _)) q12
   let q14 := Cash.Proof.pre (d X Z) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q16 := @Cash.Proof.aj (Scale.R g) q3 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q17 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Z)) q13 (Cash.Proof.right0 _ _ _ _ _ q16 q17)
   have q21 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Y Z)) q4 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (@d_nonneg g A V Y Z)
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.azr (Scale.R g) q3 q15)
   have q27 := Cash.Proof.preB (d X Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.preR (d Y Z) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q14)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   have q31 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.aj _ _ _ _)
   have q32 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q14)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj _ _ _ _)
   have q36 := Cash.Proof.preB (d Y Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := Cash.Proof.preL (d Y Z) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q14)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.preB (d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
   have q42 := Cash.Proof.mulR _ _ _ _ _ _ q39 q41 (@Cash.Proof.ajs _ _ _ _)
   have q43 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q3 q9)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q45 := Cash.Proof.mulR _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj _ _ _ _)
   have q46 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q14)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q3 q9)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q48 rfl
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs _ _ _ _)
   have q51 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q3 Cash.Proof.eps)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   have q53 := Cash.Proof.mulR _ _ _ _ _ _ q50 q52 (@Cash.Proof.ajs _ _ _ _)
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d Y Z) 1 q14)
   let q55 := Cash.Proof.pre (d X Y) 2 Cash.Proof.eps
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q57 := Cash.Proof.pre (d Y Z) 2 Cash.Proof.eps
   let q58 := Cash.Proof.node q54 q56
   have q59 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q58
   have q60 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q54 q56) q59
   let q61 := Cash.Proof.pre (d X Y) 1 q9
   have q62 := @Cash.Proof.aLeaf (Scale.R g) q3 q61 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q63 := Cash.Proof.leaf ⟨0, 2, 0⟩ q61
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 q14)
   have q65 := Cash.Proof.right0 _ _ _ _ _ q62 (@Cash.Proof.aj (Scale.R g) q3 q63 q64)
   have q66 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q58) (Cash.Proof.node q63 q64)
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q45 q53 (Cash.Proof.both _ _ _ _ _ _ _ q60 q65 q66)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q3 q5) rfl
   have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q3 2) (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y)) q69
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 rfl
   have q72 := Cash.Proof.normMul _ _ _ _ _ q70 (@Cash.Proof.normAtom (Scale.R g) q3 (d Y Z)) q71
   have q73 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Y))
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q75 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Y Z))
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q78 := @Cash.Proof.ajs (Scale.R g) q3 q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
   have q79 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q73 q74) (Cash.Proof.powDouble _ _ _ _ q75 q76) q78
   let q80 := Cash.Proof.leaf ⟨2, 0, 0⟩ q61
   have q81 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) q77) q80
   have q82 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d X Z))
   have q83 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (d Y Y))
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d Y Y) 2 Cash.Proof.eps)
   have q85 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Z) 2 Cash.Proof.eps)) q84
   have q86 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q82 q28) (Cash.Proof.powDouble _ _ _ _ q83 q37) q85
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (d X Z) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (d Y Y) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
   have q90 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q79 q72 q81) (Cash.Proof.normNeg _ _ _ q86 q89) (@Cash.Proof.left0 _ _ _ q80 _ _ _ (@Cash.Proof.both _ _ _ q77 _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _)
     (@Cash.Proof.aj _ _ q77 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q80))
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 (@d_quad g A V X Y Y Z)
   have q92 := @Cash.Proof.cLeaf (Scale.R g) q3 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Z) 2 Cash.Proof.eps)
   have q94 := Cash.Proof.right1 _ _ _ _ _ q92 (@Cash.Proof.azr (Scale.R g) q3 q93)
   have q95 := @Cash.Proof.cLeaf (Scale.R g) q3 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d Y Y) 2 Cash.Proof.eps)
   have q97 := Cash.Proof.right0 _ _ _ _ _ q95 (@Cash.Proof.azl (Scale.R g) q3 q96)
   let q98 := Cash.Proof.node q54 q96
   have q99 := @Cash.Proof.left1 (Scale.R g) _ q54 q56 (Cash.Proof.node q77 q96) q96 q98 q97 (@Cash.Proof.aj (Scale.R g) q3 q54 q96)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q94 q99 (@Cash.Proof.aj (Scale.R g) q3 q93 q98)
   have q101 := @Cash.Proof.cLeaf (Scale.R g) q3 q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left0 (Scale.R g) _ q63 q64 q80 Cash.Proof.z q64 q101 (@Cash.Proof.azl (Scale.R g) q3 q64)
   have q103 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q93 q98) q64
   have q105 := @Cash.Proof.right1 (Scale.R g) _ q54 q96 q84 Cash.Proof.z q54 q88 (@Cash.Proof.azr (Scale.R g) q3 q54)
   let q106 := Cash.Proof.node q93 q54
   have q107 := @Cash.Proof.right1 (Scale.R g) _ q93 q98 q84 q54 q106 q105 (@Cash.Proof.aj (Scale.R g) q3 q93 q54)
   have q108 := Cash.Proof.right0 _ _ _ _ _ q107 (@Cash.Proof.aj (Scale.R g) q3 q106 q64)
   have q111 := fun (q1 : ¬d X Z ≤ d X Y + d Y Z) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q8 q19 (@Cash.Proof.right1 _ _ _ _ _ _ _ q11
     (@Cash.Proof.azr _ _ _)) :); have q26 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q20 q23 q25 :); have q35 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q26 q19 q34 :); have q68 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _
     (@Cash.Proof.hadd _ _ _ _ _ _ _ q8 q23 (@Cash.Proof.ajs _ _ _ _)) q19 q67 :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q68 q91 (Cash.Proof.both _ _ _ _ _ _ _ q100 q102 q103) :);
     have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hsq _ _ q37) q104 q108 :); have q110 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q35 q109 (@Cash.Proof.both _ _ _ _ q106 q64 _ _ _
     (@Cash.Proof.both _ _ _ _ q93 q54 _ _ _ q87 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q110 :)
   exact Classical.byContradiction q111)

theorem d_add : (X+Z).d (Y+W) ≤ X.d Y + Z.d W := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (X + Z) (Y + W)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q6 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q5 q6
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@d_nonneg g A V X Y)
   let q9 := Cash.Proof.pre (d Z W) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _)) q12
   let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q16 := @Cash.Proof.aj (Scale.R g) q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q17 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q13 (Cash.Proof.right0 _ _ _ _ _ q16 q17)
   have q21 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q5 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (@d_nonneg g A V Z W)
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.left1 _ _ _ _ _ q24 (@Cash.Proof.azr (Scale.R g) q4 q15)
   have q27 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := @Cash.Proof.preR (Scale.R g) _ (d Z W) q14 Cash.Proof.eps q14 1 (@Cash.Proof.epsR (Scale.R g) q4 q14)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 (@Eq.refl Bool true)
   let q31 := Cash.Proof.pre q2 2 Cash.Proof.eps
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q33 := Cash.Proof.pre (d Z W) 1 q14
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q35 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.aj (Scale.R g) q4 q32 q34)
   have q36 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q14)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 (@Eq.refl Bool true)
   let q38 := Cash.Proof.pre (d X Y) 1 q14
   have q39 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q32 q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
   have q41 := @Cash.Proof.preL (Scale.R g) _ (d Z W) Cash.Proof.eps q14 q14 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
   have q43 := Cash.Proof.preB (d Z W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d Z W) 2 Cash.Proof.eps)
   have q47 := Cash.Proof.mulR _ _ _ _ _ _ q42 q44 (@Cash.Proof.ajs (Scale.R g) q4 q45 q46)
   have q48 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q9)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q48 rfl
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj _ _ _ _)
   have q51 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q14)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   have q53 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q9)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q56 := Cash.Proof.pre (d X Y) 1 q9
   have q57 := @Cash.Proof.ajs (Scale.R g) q4 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q58 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q58 rfl
   have q60 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q52 q54 q57) q59 (@Cash.Proof.ajs _ _ _ _)
   let q61 := Cash.Proof.pre (d X Y) 2 Cash.Proof.eps
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   let q63 := Cash.Proof.node q45 q62
   have q64 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q45 q62) (@Cash.Proof.aj (Scale.R g) q4 q46 q63)
   have q65 := @Cash.Proof.aLeaf (Scale.R g) q4 q56 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q66 := Cash.Proof.leaf ⟨0, 2, 0⟩ q56
   have q67 := Cash.Proof.right0 _ _ _ _ _ q65 (@Cash.Proof.aj (Scale.R g) q4 q66 q55)
   have q68 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q46 q63) (Cash.Proof.node q66 q55)
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q50 q60 (Cash.Proof.both _ _ _ _ _ _ _ q64 q67 q68)
   let q71 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q72 := @Cash.Proof.cLeaf (Scale.R g) q4 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y Z)) q72
   let q74 := Cash.Proof.pre (pair X W) 1 Cash.Proof.eps
   have q75 := @Cash.Proof.cLeaf (Scale.R g) q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair X W)) q75
   let q77 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   let q78 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   have q79 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
   have q80 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (pair X Z)) (@Cash.Proof.normAtom (Scale.R g) q4 (pair Y W)) q79
   let q81 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
   have q82 := @Cash.Proof.ajs (Scale.R g) q4 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
   have q83 := @Cash.Proof.ajs (Scale.R g) q4 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
   have q84 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q71) q81)
   have q85 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q76 q82) q73 (Cash.Proof.left1 _ _ _ _ _ q83 q84)
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q4 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := @Cash.Proof.cLeaf (Scale.R g) q4 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.cLeaf (Scale.R g) q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Scale.R g) q4 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.both _ _ _ _ _ _ _ q88 q89 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q91 := Cash.Proof.both _ _ _ _ _ _ _ q87 q90 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q86 q91 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q93
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q96 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78))
   have q97 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.node q95 q96)
   have q98 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q95 q96) q97
   have q99 := Cash.Proof.normSub _ _ _ _ _ q94 (Cash.Proof.normNeg _ _ _ q85 q92) q98
   have q100 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 (@pair_diff_cs g A V X Y Z W)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q74) rfl
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q56) rfl
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q71) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q77) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R g) q4 q78) rfl
   have q106 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q77) (Cash.Proof.leaf ⟨0, 2, 0⟩ q78)
   have q107 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q71) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q77) (Cash.Proof.leaf ⟨0, 2, 0⟩ q78))
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q103 (Cash.Proof.mulL _ _ _ _ _ _ q104 q105 q106) q107
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q102 q108 (@Cash.Proof.aj _ _ _ _)
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ q101 q109 (@Cash.Proof.aj _ _ _ _)
   have q111 := Cash.Proof.hmul _ _ _ _ _ q100 (@Cash.Proof.hpos (Scale.R g) q4 (⟨2, 0, 0⟩) rfl) q110
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q74) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q71) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q77) rfl
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q78) rfl
   have q116 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q77) (Cash.Proof.leaf ⟨2, 0, 0⟩ q78)
   let q117 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q77) (Cash.Proof.leaf ⟨2, 0, 0⟩ q78)
   have q118 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q71) q117
   have q119 := Cash.Proof.mulR _ _ _ _ _ _ q113 (Cash.Proof.mulR _ _ _ _ _ _ q114 q115 q116) q118
   have q120 := Cash.Proof.mulR _ _ _ _ _ _ q112 q119 (@Cash.Proof.aj _ _ _ _)
   have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) q85 q120
   have q122 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y))
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   have q124 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W))
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d Z W) 2 Cash.Proof.eps)
   have q128 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q122 q123) (Cash.Proof.powDouble _ _ _ _ q124 q125) (@Cash.Proof.ajs (Scale.R g) q4 q126 q127)
   have q129 := @Cash.Proof.ajs (Scale.R g) q4 q126 (Cash.Proof.leaf ⟨0, 2, 0⟩ q74)
   let q130 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q74) q126
   have q131 := Cash.Proof.left1 _ _ _ _ _ q129 (@Cash.Proof.aj (Scale.R g) q4 q127 q130)
   let q132 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q71) q117
   have q133 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q127 q130) q132
   have q134 := Cash.Proof.normAdd _ _ _ _ _ q128 q121 (Cash.Proof.right0 _ _ _ _ _ q131 q133)
   have q135 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)
   have q136 := @Cash.Proof.cLeaf (Scale.R g) q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q138 := @Cash.Proof.normNeg (Scale.R g) _ (q2 ^ 2) q32 q137 (Cash.Proof.powDouble _ _ _ _ q135 q28) q136
   let q139 := Cash.Proof.node q137 q127
   have q140 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q127 q137) (@Cash.Proof.aj (Scale.R g) q4 q139 q130)
   have q141 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q139 q130) q132
   have q142 := Cash.Proof.normSub _ _ _ _ _ q134 q138 (Cash.Proof.left0 _ _ _ _ _ q140 q141)
   have q143 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q142 (@d_add_sq g A V X Y Z W)
   have q144 := @Cash.Proof.cLeaf (Scale.R g) q4 q71 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q145 := @Cash.Proof.cLeaf (Scale.R g) q4 q77 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q146 := @Cash.Proof.cLeaf (Scale.R g) q4 q78 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q144 q147 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q149 := Cash.Proof.leaf ⟨2, 0, 0⟩ q56
   have q150 := Cash.Proof.left1 _ _ _ _ _ q148 (@Cash.Proof.azr (Scale.R g) q4 q149)
   have q151 := @Cash.Proof.cLeaf (Scale.R g) q4 q74 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q152 := Cash.Proof.right0 _ _ _ _ _ q151 (@Cash.Proof.azl (Scale.R g) q4 q126)
   let q153 := Cash.Proof.node q139 q126
   have q154 := @Cash.Proof.right1 (Scale.R g) _ q139 q130 (Cash.Proof.leaf ⟨2, 0, 0⟩ q74) q126 q153 q152 (@Cash.Proof.aj (Scale.R g) q4 q139 q126)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q154 q150 (@Cash.Proof.aj (Scale.R g) q4 q153 q149)
   have q156 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q111 q143 q155
   have q157 := @Cash.Proof.cLeaf (Scale.R g) q4 q56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q158 := @Cash.Proof.left0 (Scale.R g) _ q66 q55 q149 Cash.Proof.z q55 q157 (@Cash.Proof.azl (Scale.R g) q4 q55)
   have q159 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (d Z W) 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.right1 (Scale.R g) _ q137 q127 q46 Cash.Proof.z q137 q159 (@Cash.Proof.azr (Scale.R g) q4 q137)
   have q161 := @Cash.Proof.cLeaf (Scale.R g) q4 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := @Cash.Proof.left1 (Scale.R g) _ q45 q62 q126 Cash.Proof.z q45 q161 (@Cash.Proof.azr (Scale.R g) q4 q45)
   let q163 := Cash.Proof.node q137 q45
   have q164 := @Cash.Proof.both (Scale.R g) _ q46 q63 q139 q126 q137 q45 q163 q160 q162 (@Cash.Proof.aj (Scale.R g) q4 q137 q45)
   have q165 := Cash.Proof.both _ _ _ _ _ _ _ q164 q158 (@Cash.Proof.aj (Scale.R g) q4 q163 q55)
   have q168 := fun (q1 : ¬q2 ≤ d X Y + d Z W) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q8 q19 (@Cash.Proof.right1 _ _ _ _ _ _ _ q11
     (@Cash.Proof.azr _ _ _)) :); have q26 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q20 q23 q25 :); have q40 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q26 q19 (Cash.Proof.mulR _ _ _ _ _ _ q35 q37 q39) :);
     have q70 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hadd _ _ _ _ _ _ _ q8 q23 (@Cash.Proof.ajs _ _ _ _)) q19 q69 :); have q166 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q70 q156 q165 :);
     have q167 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q40 q166 (@Cash.Proof.both _ _ _ _ q163 q55 _ _ _ (@Cash.Proof.both _ _ q32 q34 q137 q45 _ _ _ q136 (@Cash.Proof.cLeaf _ _ q33 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q167 :)
   exact Classical.byContradiction q168)

theorem abs_pair_diff :
    |X.pair Z + Y.pair W - X.pair W - Y.pair Z| ≤ X.d Y * Z.d W := by
  have h := X.pair_diff_cs Y W Z
  rw [W.d_comm Z] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := pair X Z + pair Y W - pair X W - pair Y Z
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := |q2|
   let q8 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y Z)) q9
   let q11 := Cash.Proof.pre (pair X W) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X W)) q12
   let q14 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   let q15 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Z)) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y W)) q16
   let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q13 (@Cash.Proof.ajs (Scale.R g) q6 q18 q19)
   have q21 := @Cash.Proof.ajs (Scale.R g) q6 q18 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   let q22 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q18
   have q23 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.aj (Scale.R g) q6 q19 q22)
   let q24 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q25 := @Cash.Proof.cLeaf (Scale.R g) q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q25
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   let q28 := Cash.Proof.node q27 q19
   have q29 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q19 q27) (@Cash.Proof.aj (Scale.R g) q6 q28 q22)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q10 q23) q26 q29
   have q32 := fun (q4 : q7 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q4
   have q34 := @Cash.Proof.cLeaf (Scale.R g) q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q39 := Cash.Proof.both _ _ _ _ _ _ _ q35 q38 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q34 q39 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q41 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q10 q23) q40
   have q42 := Cash.Proof.normSub _ _ _ _ _ q41 q26 (@Cash.Proof.left0 _ _ _ _ q27 _ _ (@Cash.Proof.ajs _ _ _ q27) (@Cash.Proof.aj _ _ _ _))
   have q44 := fun (q33 : q7 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q33
   have q45 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q2)
   have q47 := @Cash.Proof.epsL (Scale.R g) q6 (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d X Y) _ _ _ 1 q47) rfl
   have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Y)) (@Cash.Proof.normAtom (Scale.R g) q6 (d Z W)) q48
   have q50 := Cash.Proof.normSub _ _ _ _ _ q49 q41 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (@pair_diff_cs g A V X Y Z W)
   have q52 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 1 (Cash.Proof.pre (d Z W) 1 Cash.Proof.eps)))
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) (Cash.Proof.normNeg _ _ _ q49 q52) q53
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y W)) q37
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X W)) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y Z)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Z)) q36) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) q60 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q62 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf (Scale.R g) q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q9 q64 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q66 := Cash.Proof.both _ _ _ _ _ _ _ q12 q65 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q67 := Cash.Proof.normSub _ _ _ _ _ q49 (Cash.Proof.normNeg _ _ _ q61 q66) (@Cash.Proof.right1 _ _ q19 q22 _ _ _ (@Cash.Proof.aj _ _ _ q22) (@Cash.Proof.aj _ _ q19 _))
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 h
   have q71 := fun (q1 : ¬q3 ≤ d X Y * d Z W) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ _ _ _ _ q51 q55 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
     (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.left0 _ _ _ _ _ _ _ q52 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q58 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q28 q22)) =>
     have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q56 (@Cash.Proof.both _ _ q28 q22 _ _ _ _ _ (@Cash.Proof.both _ _ q27 q19 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) q34 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) q39
     (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q57 :) :); have q59 := (Or.resolve_left (Or.imp q32 q44 (And.right (And.right q45))) q58 :); have q69 := (Cash.Proof.hadd _ _ _ _ _ q68 q55
     (@Cash.Proof.both _ _ q19 _ _ _ _ q22 _ (@Cash.Proof.ajs _ _ q19 _) (@Cash.Proof.left0 _ _ _ q22 _ _ q22 q52 (@Cash.Proof.azl _ _ q22)) (@Cash.Proof.aj _ _ _ q22)) :); have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q69
     (@Cash.Proof.both _ _ _ _ _ q22 _ _ _ (@Cash.Proof.both _ _ q27 _ _ q19 _ _ _ (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) q12 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) q65 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q70 :)
   exact Classical.byContradiction q71)

theorem abs_pair_sub :
    |X.pair Z - Y.pair Z| ≤ X.d Y * Z.norm := by
  simpa using X.abs_pair_diff Y Z 0

theorem abs_pair :
    |X.pair Y| ≤ X.norm * Y.norm := by simpa using X.abs_pair_sub 0 Y

theorem abs_tr_sub :
    |X.tr - Y.tr| ≤ X.d Y * V.mass.sqrt := by
  have h : (V.const 1).norm = V.mass.sqrt := by
    apply (sq_eq_sq₀ (norm_nonneg ..) V.mass.sqrt_props.1).mp
    rw [V.mass.sqrt_props.2,max_eq_left V.mass_nonneg]
    (suffices q0 : (Scale.R g) → (Scale.R g) → @Eq (Scale.R g) (1 ^ 2) 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_const g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X) 1
        have q2 := @Joint.stat_mass g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X X (joint X X)
        have q5 := fun (q3 : Scale.R g) (q4 : Scale.R g) => q0 q3 q4
        exact Joint.stat_eq _ (Joint.stat_norm _ q1) q2 (@Joint.last _ A V X X (joint X X) _ q5)); intro _ _); 
            (set_option backward.isDefEq.respectTransparency false in
             have q3 := @Scale.instIsStrictOrderedRingR g
             let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
             have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normOne (Scale.R g) q4)
             have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps) rfl
             have q7 := @Cash.Proof.cLeaf (Scale.R g) q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q8 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q6) q7
             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) q8 q7
             have q10 := fun (q2 : @Cash.Proof.cmp (Scale.R g) _ Cash.Proof.Kind.gt (1 ^ 2) 1) => Cash.Proof.certify _ _ _ _ q9 q2
             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) q7
             have q13 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q6) q12 q7
             have q14 := fun (q11 : @Cash.Proof.cmp (Scale.R g) _ Cash.Proof.Kind.gt 1 (1 ^ 2)) => Cash.Proof.certify _ _ _ _ q13 q11
             have q16 := @Cash.Proof.mzl (Scale.R g) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
             have q17 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q4) q16
             have q19 := fun (q15 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q18 := (Cash.Proof.hadd _ _ _ _ _ q15 q17 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q18 :)
             have q22 := fun (q1 : @Not (@Eq (Scale.R g) (1 ^ 2) 1)) => have q20 := (Or.resolve_left (Or.imp q10 q14 (Cash.Proof.neCases _ _ _ q1)) q19 :); have q21 := (Cash.Proof.hadd _ _ _ _ _ q20 (@Cash.Proof.hz (Scale.R g) q4)
               (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q21 :)
             exact Classical.byContradiction q22)
  simpa [h] using X.abs_pair_sub Y (V.const 1)

theorem abs_d_sub : |X.d Z - Y.d Z| ≤ X.d Y := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d X Z - d Y Z
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (d Y Z) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y Z)) q8
   let q10 := Cash.Proof.pre (d X Z) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) q9 (@Cash.Proof.aj (Scale.R g) q6 q11 q12)
   have q14 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q14
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   let q17 := Cash.Proof.node q11 q16
   have q18 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q11 q16) (@Cash.Proof.aj (Scale.R g) q6 q17 q12)
   have q20 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q15 q18) q4
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q25 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q16
   let q26 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q16
   have q27 := @Cash.Proof.aj (Scale.R g) q6 q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q24) q15 (Cash.Proof.left0 _ _ _ _ _ q25 q27)
   have q30 := fun (q21 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 q21
   have q31 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q2)
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom (Scale.R g) q6 (d Y Z)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normNeg _ _ _ q11 _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) q22) (@Cash.Proof.ajs _ _ _ _)) (@d_triangle g A V X Y Z)
   have q34 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Y)) q34
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q35 (@Cash.Proof.aj _ _ _ _)
   have q42 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (d Y X) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y X)) q42
   have q44 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d Y X) 1 Cash.Proof.eps))
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Y)) q43 q44
   have q46 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 (@d_comm g A V Y X)
   have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q12 _ (@Cash.Proof.normAdd _ _ _ _ _ q11 _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y X)) (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z))
     (@Cash.Proof.ajs _ _ _ q11)) q9 (@Cash.Proof.left1 _ _ q11 _ q12 _ _ (@Cash.Proof.ajs _ _ _ q12) (@Cash.Proof.aj _ _ q11 _))) (@d_triangle g A V Y X Z)
   have q50 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre (d Y X) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q34 q50 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q55 := fun (q1 : ¬q3 ≤ d X Y) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q40 := (fun (q32 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17 q12)) =>
     have q38 := (Cash.Proof.hadd _ _ _ _ _ q37 q32 (@Cash.Proof.both _ _ _ _ q17 q12 q11 _ _ (@Cash.Proof.right1 _ _ q11 q16 _ _ q11 q14 (@Cash.Proof.azr _ _ q11)) (@Cash.Proof.aj _ _ _ q12) (@Cash.Proof.aj _ _ q11 _)) :);
     have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q38 (@Cash.Proof.both _ _ _ _ q11 _ _ _ _ (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.both _ _ _ _ _ q12 _ _ _ q34 q8 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z))
     (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q39 :) :); have q53 := (fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))) =>
     have q48 := (Cash.Proof.hadd _ _ _ _ _ q41 q47 (@Cash.Proof.both _ _ q26 _ q11 _ q16 _ _ (@Cash.Proof.left0 _ _ _ q16 q11 _ q16 (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) (@Cash.Proof.azl _ _ q16)) (@Cash.Proof.right0 _ _ q12 _ _ _ _ q8
     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q16 _)) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q37 q48 (@Cash.Proof.both _ _ _ _ q16 _ _ _ _ q14 (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.azl _ _ _)) :);
     have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q49 q51 :); (Cash.Proof.hfalse q52 :) :); (Or.elim (Or.imp q20 q30 (And.right (And.right q31))) q40 q53 :)
   exact Classical.byContradiction q55)

theorem abs_d_sub_pair :
    |X.d Z - Y.d W| ≤ X.d Y + Z.d W := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d X Z - d Y W
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (d Y W) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y W)) q8
   let q10 := Cash.Proof.pre (d X Z) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) q9 (@Cash.Proof.aj (Scale.R g) q6 q11 q12)
   let q14 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q18 := Cash.Proof.node q17 q11
   have q19 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q11 q17) (@Cash.Proof.aj (Scale.R g) q6 q18 q12)
   have q21 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q16 q19) q4
   have q23 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q27 := Cash.Proof.node q17 q26
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q29 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q26 q17) (@Cash.Proof.aj (Scale.R g) q6 q27 q28)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q25) q16 q29
   have q32 := fun (q22 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q22
   have q33 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q2)
   let q35 := d X Z - d Y Z
   let q36 := Cash.Proof.pre (d Y Z) 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q6 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q23 q37 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ _ q11 _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Z)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
     (@Cash.Proof.aj _ _ q11 _)) q38
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q35|)) q39 (@Cash.Proof.ajs _ _ _ _)
   have q41 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q35)
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 (And.left q41)
   have q43 := @Cash.Proof.cLeaf (Scale.R g) q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Y Z)) q43
   let q45 := Cash.Proof.pre (d Z Y) 1 Cash.Proof.eps
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Z Y)) q44 (@Cash.Proof.ajs (Scale.R g) q6 q46 q47)
   have q49 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q48 (@d_comm g A V Y Z)
   let q50 := Cash.Proof.pre (d Z W) 1 Cash.Proof.eps
   have q51 := @Cash.Proof.cLeaf (Scale.R g) q6 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q52 := Cash.Proof.pre (d X Y) 1 Cash.Proof.eps
   have q53 := @Cash.Proof.cLeaf (Scale.R g) q6 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q51 q53 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _)) q54
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q57 := @Cash.Proof.aj (Scale.R g) q6 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q59 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)) q58
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) q55 (Cash.Proof.right0 _ _ _ _ _ q57 q59)
   have q63 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q12 _ (@Cash.Proof.normAtom _ _ _) q9 (@Cash.Proof.ajs _ _ _ q12)) (@d_comm g A V Y W)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q7) rfl
   let q65 := Cash.Proof.pre (d W Y) 1 Cash.Proof.eps
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q65) rfl
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj (Scale.R g) q6 q28 q67)
   let q70 := d Z Y - d W Y
   have q71 := @Cash.Proof.cLeaf (Scale.R g) q6 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.cLeaf (Scale.R g) q6 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ _ _ q46 q67 _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Z Y)) (@Cash.Proof.normNeg _ _ _ _ q67 (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ q65 _ _ rfl))
     (@Cash.Proof.ajs _ _ q46 q67)) q73
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q70|)) q74 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q76 := And.right (@Cash.Rules.abs_rule (Scale.R g) q6 q70)
   have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 (And.left q76)
   let q78 := Cash.Proof.pre |q70| 1 Cash.Proof.eps
   have q79 := @Cash.Proof.cLeaf (Scale.R g) q6 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q70|)) q79
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d Z W)) q80 (@Cash.Proof.aj (Scale.R g) q6 q81 q82)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 (@abs_d_sub g A V Z W Y)
   let q85 := Cash.Proof.pre |q35| 1 Cash.Proof.eps
   have q86 := @Cash.Proof.cLeaf (Scale.R g) q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q35|)) q86
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q85
   have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (d X Y)) q87 (@Cash.Proof.aj (Scale.R g) q6 q88 q89)
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 (@abs_d_sub g A V X Y Z)
   have q92 := Cash.Proof.hadd _ _ _ _ _ q84 q91 (@Cash.Proof.left1 _ _ q81 q82 _ _ _ (@Cash.Proof.right1 _ _ q88 q89 q82 _ _ (@Cash.Proof.ajs _ _ q82 q89) (@Cash.Proof.aj _ _ q88 _)) (@Cash.Proof.aj _ _ q81 _))
   have q93 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.right1 _ _ q89 q82 _ _ q89 q79 (@Cash.Proof.azr _ _ q89)) (@Cash.Proof.aj (Scale.R g) q6 q88 q89)
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   let q95 := Cash.Proof.node q88 q89
   have q96 := Cash.Proof.left1 _ _ _ _ _ q93 (@Cash.Proof.aj (Scale.R g) q6 q94 q95)
   let q97 := Cash.Proof.node q94 q95
   have q98 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q97
   have q99 := @Cash.Proof.aj (Scale.R g) q6 q81 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q97)
   have q100 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q96 q98) q99
   have q101 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q77 q92 q100
   have q103 := @Cash.Proof.cLeaf (Scale.R g) q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.right0 (Scale.R g) _ q88 q89 q58 Cash.Proof.z q89 q103 (@Cash.Proof.azl (Scale.R g) q6 q89)
   have q105 := @Cash.Proof.both (Scale.R g) _ q46 q58 q94 q95 Cash.Proof.z q89 q89 q72 q104 (@Cash.Proof.azl (Scale.R g) q6 q89)
   have q106 := @Cash.Proof.cLeaf (Scale.R g) q6 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q47 q11) q106 (@Cash.Proof.azr _ _ _)
   let q108 := Cash.Proof.node q11 q47
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q15 q107 (@Cash.Proof.azl (Scale.R g) q6 q108)
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ q109 q105 (@Cash.Proof.aj (Scale.R g) q6 q108 q89)
   have q115 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q43 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q117 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q85) q108
   have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q35|)) (Cash.Proof.normNeg _ _ _ q39 q116) q117
   have q119 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q118 (And.left (And.right q41))
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q36) rfl
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q45) rfl
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q123 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj (Scale.R g) q6 q122 q94)
   have q126 := @Cash.Proof.cLeaf (Scale.R g) q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf (Scale.R g) q6 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q126 q127 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
   have q130 := @Cash.Proof.aj (Scale.R g) q6 q67 (Cash.Proof.node q46 q129)
   have q131 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q129 q46) q130
   have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (|q70|)) (Cash.Proof.normNeg _ _ _ q74 q128) q131
   have q133 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q132 (And.left (And.right q76))
   let q134 := Cash.Proof.node q46 q95
   have q135 := @Cash.Proof.left1 (Scale.R g) _ q46 q129 (Cash.Proof.node q88 (Cash.Proof.node q89 q82)) q95 q134 q93 (@Cash.Proof.aj (Scale.R g) q6 q46 q95)
   have q136 := Cash.Proof.left1 _ _ _ _ _ q135 (@Cash.Proof.aj (Scale.R g) q6 q67 q134)
   have q137 := @Cash.Proof.aj (Scale.R g) q6 q81 (Cash.Proof.node q67 q134)
   have q138 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q133 q92 (Cash.Proof.right1 _ _ _ _ _ q136 q137)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q127 q104 (@Cash.Proof.azl (Scale.R g) q6 q89)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q122 q26) q106 (@Cash.Proof.azr _ _ _)
   let q142 := Cash.Proof.node q26 q122
   have q143 := Cash.Proof.both _ _ _ _ _ _ _ q15 q141 (@Cash.Proof.azl (Scale.R g) q6 q142)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q140 (@Cash.Proof.aj (Scale.R g) q6 q142 q89)
   have q149 := fun (q1 : ¬q3 ≤ d X Y + d Z W) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 (Cash.Proof.negLE _ _ _ q1) :); have q62 := (Cash.Proof.hadd _ _ _ _ _ q49 q61 (@Cash.Proof.both _ _ q47 q46 _ q58 _ _ _
     (@Cash.Proof.right1 _ _ q56 _ q47 _ _ (@Cash.Proof.aj _ _ q47 _) (@Cash.Proof.aj _ _ q56 _)) (@Cash.Proof.aj _ _ q46 q58) (@Cash.Proof.aj _ _ _ _)) :); have q113 := (fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq
     (Cash.Proof.node q18 q12)) => have q69 := (Cash.Proof.hadd _ _ _ _ _ q34 (Cash.Proof.heqMul _ _ _ q63 q68) (@Cash.Proof.left1 _ _ q18 q12 _ q67 _ (@Cash.Proof.right0 _ _ q28 q67 q12 _ q67 q24 (@Cash.Proof.azl _ _ q67))
     (@Cash.Proof.aj _ _ q18 q67)) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q69 q101 (@Cash.Proof.both _ _ q18 q67 q81 _ _ q97 _ (@Cash.Proof.left1 _ _ q17 q11 q81 _ _ (@Cash.Proof.aj _ _ q11 q81)
     (@Cash.Proof.aj _ _ q17 _)) (@Cash.Proof.right0 _ _ _ q97 q67 _ q97 q71 (@Cash.Proof.azl _ _ q97)) (@Cash.Proof.aj _ _ _ q97)) :); have q111 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q62 q102 q110 :);
     have q112 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q111 (@Cash.Proof.both _ _ _ _ q108 q89 _ _ _ (@Cash.Proof.both _ _ q26 _ q11 q47 _ _ _ (@Cash.Proof.cLeaf _ _ q10 _ _ rfl) q43 (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z)) q86 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q112 :) :); have q124 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q49 q123) q61
     (@Cash.Proof.both _ _ q122 q94 _ q58 _ _ _ (@Cash.Proof.right1 _ _ q56 _ q122 _ _ (@Cash.Proof.aj _ _ q122 _) (@Cash.Proof.aj _ _ q56 _)) (@Cash.Proof.aj _ _ q94 q58) (@Cash.Proof.aj _ _ _ _)) :); have q147 := (fun
     (q114 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27 q28)) => have q125 := (Cash.Proof.hadd _ _ _ _ _ q114 q63 (@Cash.Proof.left1 _ _ q27 q28 _ _ _ (@Cash.Proof.right0 _ _ q12 _ q28 _ _ q8 (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.aj _ _ q27 _)) :); have q139 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q125 q138 (@Cash.Proof.both _ _ q27 _ q81 _ _ q134 _ (@Cash.Proof.left1 _ _ q17 q26 q81 _ _ (@Cash.Proof.aj _ _ q26 q81)
     (@Cash.Proof.aj _ _ q17 _)) (@Cash.Proof.right0 _ _ q67 q134 _ _ q134 q126 (@Cash.Proof.azl _ _ q134)) (@Cash.Proof.aj _ _ _ q134)) :); have q145 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q124 q139 q144 :);
     have q146 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q119 q145 (@Cash.Proof.both _ _ q108 _ q142 q89 _ _ _ q38 q86 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q146 :) :);
     (Or.elim (Or.imp q21 q32 (And.right (And.right q33))) q113 q147 :)
   exact Classical.byContradiction q149)

theorem abs_norm_sub : |X.norm - Y.norm| ≤ X.d Y := X.abs_d_sub Y 0

theorem d_le : X.d Y ≤ X.norm + Y.norm := by simpa using X.d_triangle 0 Y

theorem norm_add : (X+Y).norm ≤ X.norm + Y.norm := by simpa using X.d_add 0 Y 0

theorem d_add_right : (X+Z).d (Y+Z) ≤ X.d Y := by simpa using X.d_add Y Z Z

section
variable {t : g.R} (h : 0 ≤ t) (k : t ≤ 1)
include h k

theorem pair_seg :
    (1-t)*X.pair Z + t*Y.pair Z ≤ (X.seg Y t).pair Z := by
  rw [seg_eq X Y h k]
  simpa [max_eq_left h,max_eq_left (sub_nonneg.mpr k)] using
    pair_superadd ((1-t) • X) (t • Y) Z

theorem norm_seg_sq :
    (X.seg Y t).norm ^ 2 = (1-t)*X.norm ^ 2 + t*Y.norm ^ 2 - t*(1-t)*X.d Y ^ 2 := by
  (suffices q0 : ∀ (x y : Scale.R g), ((1 - min (max t 0) 1) * x + min (max t 0) 1 * y) ^ 2 = (1 - t) * x ^ 2 + t * y ^ 2 - t * (1 - t) * (x - y) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have q3 := Joint.stat_add _ (Joint.stat_mul _ (1 - t) (Joint.stat_norm _ q1)) (Joint.stat_mul _ t (Joint.stat_norm _ q2))
      have q4 := Joint.stat_mul _ (t * (1 - t)) (Joint.stat_d _ q1 q2)
      have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
      exact Joint.stat_eq _ (@Joint.stat_norm g A V X Y _ _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ t (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _))) (Joint.stat_sub _ q3 q4) (@Joint.last _ A V X Y
        (joint X Y) _ q7)); intro _ _)
  rw [max_eq_left h,min_eq_left k]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := ((1 - t) * qi1 + t * qi2) ^ 2
   let q3 := (1 - t) * qi1 ^ 2 + t * qi2 ^ 2 - t * (1 - t) * (qi1 - qi2) ^ 2
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1)
   have q8 := Cash.Proof.preB qi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   let q10 := Cash.Proof.pre qi1 2 Cash.Proof.eps
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q10) rfl
   have q12 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q10)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
   have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj _ _ _ _)
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (Cash.Proof.powDouble _ _ _ _ q7 q9) q14
   have q16 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2)
   have q17 := Cash.Proof.preB qi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   let q19 := Cash.Proof.pre qi2 2 Cash.Proof.eps
   have q20 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (Cash.Proof.powDouble _ _ _ _ q16 q18) q21
   have q23 := Cash.Proof.normAdd _ _ _ _ _ q15 q22 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q24 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) q24
   have q26 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q6) q25 q26
   have q28 := @Cash.Proof.epsR (Scale.R g) q6 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   have q32 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) q27 (Cash.Proof.mulR _ _ _ _ _ _ q29 q31 q32)
   let q34 := Cash.Proof.pre qi2 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf (Scale.R g) q6 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q35
   let q37 := Cash.Proof.pre qi1 1 Cash.Proof.eps
   have q38 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q36 q38
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q41 := Cash.Proof.preR qi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q6 q34)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
   have q43 := Cash.Proof.mulR _ _ _ _ _ _ q40 q42 (@Cash.Proof.aj _ _ _ _)
   have q44 := Cash.Proof.preL qi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q34)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
   have q46 := Cash.Proof.mulR _ _ _ _ _ _ q45 q9 (@Cash.Proof.ajs _ _ _ _)
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q48 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q47
   let q49 := Cash.Proof.pre qi1 1 q34
   have q50 := @Cash.Proof.aLeaf (Scale.R g) q6 q49 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj _ _ _ _)
   have q52 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q39) (Cash.Proof.mulL _ _ _ _ _ _ q43 q46 q51)
   have q53 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q6 q49)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q53 rfl
   have q55 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q6 q19)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
   have q57 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q6 q10)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q57 rfl
   have q59 := Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@Cash.Proof.ajs _ _ _ _)
   let q60 := Cash.Proof.pre t 2 q10
   let q61 := Cash.Proof.pre t 2 q19
   let q62 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)
   let q63 := Cash.Proof.pre t 2 q49
   let q64 := Cash.Proof.leaf ⟨2, 0, 0⟩ q63
   have q65 := Cash.Proof.mulR _ _ _ _ _ _ q59 q54 (@Cash.Proof.ajs (Scale.R g) q6 q62 q64)
   have q66 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q49)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q66 rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ q21 q68 (@Cash.Proof.ajs _ _ _ _)
   let q70 := Cash.Proof.pre t 1 q10
   let q71 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q19))
   let q72 := Cash.Proof.pre t 1 q49
   let q73 := Cash.Proof.leaf ⟨0, 2, 0⟩ q72
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q69 q67 (@Cash.Proof.ajs (Scale.R g) q6 q71 q73)
   have q75 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q64 q62) (Cash.Proof.node q73 q71)
   have q76 := Cash.Proof.normMul _ _ _ _ _ q33 q52 (Cash.Proof.mulL _ _ _ _ _ _ q65 q74 q75)
   have q77 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf (Scale.R g) q6 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q79 := @Cash.Proof.cLeaf (Scale.R g) q6 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q81 := Cash.Proof.both _ _ _ _ _ _ _ q77 q80 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q82 := @Cash.Proof.cLeaf (Scale.R g) q6 q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf (Scale.R g) q6 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.cLeaf (Scale.R g) q6 (Cash.Proof.pre t 1 q19) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := Cash.Proof.both _ _ _ _ _ _ _ q83 q84 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ q81 q86 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q88 := Cash.Proof.leaf ⟨0, 2, 0⟩ q63
   let q89 := Cash.Proof.node q88 q47
   let q90 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)
   have q91 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q47 q88) (@Cash.Proof.aj (Scale.R g) q6 q89 q90)
   have q92 := @Cash.Proof.aLeaf (Scale.R g) q6 q70 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q84 (@Cash.Proof.azr _ _ _)
   let q94 := Cash.Proof.leaf ⟨2, 0, 0⟩ q72
   have q95 := @Cash.Proof.aj (Scale.R g) q6 q94 (Cash.Proof.leaf ⟨0, 2, 0⟩ q70)
   have q96 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q89 q90) (Cash.Proof.node q94 (Cash.Proof.leaf ⟨0, 2, 0⟩ q70))
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q91 (Cash.Proof.right1 _ _ _ _ _ q93 q95) q96
   have q98 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q76 q87) q97
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q37) rfl
   have q100 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q37)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
   have q102 := Cash.Proof.mulL _ _ _ _ _ _ q99 q101 (@Cash.Proof.aj _ _ _ _)
   have q103 := Cash.Proof.normMul _ _ _ _ _ q27 (@Cash.Proof.normAtom (Scale.R g) q6 qi1) q102
   have q104 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q34)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 t) (@Cash.Proof.normAtom (Scale.R g) q6 qi2) q105
   have q107 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q37)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q34))
   have q108 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q37)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q34)))
   have q109 := Cash.Proof.normAdd _ _ _ _ _ q103 q106 (Cash.Proof.left1 _ _ _ _ _ q107 q108)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q8) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q44) rfl
   have q112 := Cash.Proof.mulR _ _ _ _ _ _ q110 q111 (@Cash.Proof.ajs _ _ _ _)
   let q113 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q9 q112 (@Cash.Proof.aj (Scale.R g) q6 q47 q113)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q8) rfl
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q44) rfl
   have q117 := Cash.Proof.mulR _ _ _ _ _ _ q115 q116 (@Cash.Proof.ajs _ _ _ _)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q41) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q17) rfl
   have q120 := Cash.Proof.mulR _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj _ _ _ _)
   have q121 := @Cash.Proof.aLeaf (Scale.R g) q6 q63 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q122 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj (Scale.R g) q6 q88 q90)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q8) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q41) rfl
   have q126 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.ajs _ _ _ _)
   have q127 := @Cash.Proof.ajs (Scale.R g) q6 q113 (Cash.Proof.node q88 q90)
   have q128 := Cash.Proof.mulR _ _ _ _ _ _ q126 (Cash.Proof.mulL _ _ _ _ _ _ q117 q120 q123) q127
   have q129 := Cash.Proof.mulL _ _ _ _ _ _ q114 q128 (@Cash.Proof.both _ _ q47 q113 _ q113 _ _ _ q91 (@Cash.Proof.both _ _ _ _ _ _ q94 _ _ (@Cash.Proof.aLeaf _ _ q72 _ _ _ rfl) q92 q95) q96)
   have q130 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q109) q129
   have q131 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q133 := Cash.Proof.both _ _ _ _ _ _ _ q131 q132 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q134 := @Cash.Proof.cLeaf (Scale.R g) q6 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := @Cash.Proof.cLeaf (Scale.R g) q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q133 q136 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q138 := @Cash.Proof.cLeaf (Scale.R g) q6 q72 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf (Scale.R g) q6 q70 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q137 q140 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q142 := Cash.Proof.normSub _ _ _ _ _ q98 (Cash.Proof.normNeg _ _ _ q130 q141) q141
   have q143 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q142 q4
   have q146 := fun (q144 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ _ _ q130 (@Cash.Proof.normNeg _ _ q3 _ _ q98 q141) q141) q144
   have q148 := @Cash.Proof.mzl (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q149 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) q6) q148
   have q151 := fun (q147 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have q150 := (Cash.Proof.hadd _ _ _ _ _ q147 q149 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q150 :)
   have q154 := fun (q1 : ¬q2 = q3) => have q152 := (Or.resolve_left (Or.imp q143 q146 (Cash.Proof.neCases _ _ _ q1)) q151 :); have q153 := (Cash.Proof.hadd _ _ _ _ _ q152 (@Cash.Proof.hz (Scale.R g) q6) (@Cash.Proof.azl
     (Scale.R g) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q153 :)
   exact Classical.byContradiction q154)

/-- The CAT(0) squared distance inequality. -/
theorem d_seg_sq :
    (X.seg Y t).d Z ^ 2 ≤ (1-t)*X.d Z ^ 2 + t*Y.d Z ^ 2 - t*(1-t)*X.d Y ^ 2 := by
  rw [d_sq,norm_seg_sq _ _ h k,d_sq X Z,d_sq Y Z]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t * (1 - t) * d X Y ^ 2
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := @Cash.Proof.normAtom (Scale.R g) q5 (pair (seg X Y t) Z)
   let q7 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q7) rfl
   have q9 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q7)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q11 := Cash.Proof.mulL _ _ _ _ _ _ q8 q10 (@Cash.Proof.ajs _ _ _ _)
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom _ _ t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R g) q5 (pair X Z)) q11
   let q13 := Cash.Proof.pre (pair Y Z) 1 Cash.Proof.eps
   have q14 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q13)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) (@Cash.Proof.normAtom (Scale.R g) q5 (pair Y Z)) q15
   have q17 := Cash.Proof.normAdd _ _ _ _ _ q12 q16 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   let q18 := Cash.Proof.pre t 1 q7
   have q19 := @Cash.Proof.cLeaf (Scale.R g) q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q20 := Cash.Proof.pre t 1 q13
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q19 q23 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q17 q24) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (@pair_seg _ A V X Y Z _ h k)
   have q27 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (norm X))
   have q28 := Cash.Proof.preB (norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   let q30 := Cash.Proof.pre (norm X) 2 Cash.Proof.eps
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q30) rfl
   have q32 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q30)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q31 q33 (@Cash.Proof.aj _ _ _ _)
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (Cash.Proof.powDouble _ _ _ _ q27 q29) q34
   have q36 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (norm Y))
   have q37 := Cash.Proof.preB (norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   have q39 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q39) rfl
   have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) (Cash.Proof.powDouble _ _ _ _ q36 q38) q40
   have q42 := Cash.Proof.normAdd _ _ _ _ _ q35 q41 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q43 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) q43
   have q45 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q5) q44 q45
   have q47 := @Cash.Proof.epsR (Scale.R g) q5 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q49 rfl
   have q51 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q52 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) q46 (Cash.Proof.mulR _ _ _ _ _ _ q48 q50 q51)
   have q53 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (d X Y))
   have q54 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := @Cash.Proof.epsL (Scale.R g) q5 (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 2 q56) rfl
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q56) rfl
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj _ _ _ _)
   have q60 := Cash.Proof.normMul _ _ _ _ _ q52 (Cash.Proof.powDouble _ _ _ _ q53 q55) q59
   let q61 := Cash.Proof.pre t 2 (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps)
   have q62 := @Cash.Proof.cLeaf (Scale.R g) q5 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q63 := Cash.Proof.pre t 1 (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps)
   have q64 := @Cash.Proof.cLeaf (Scale.R g) q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q62 q64 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q66 := Cash.Proof.normSub _ _ _ _ _ q42 (Cash.Proof.normNeg _ _ _ q60 q65) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _))
   have q67 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (norm Z))
   have q68 := Cash.Proof.preB (norm Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q5 Cash.Proof.eps)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
   have q70 := Cash.Proof.normAdd _ _ _ _ _ q66 (Cash.Proof.powDouble _ _ _ _ q67 q69) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   let q71 := Cash.Proof.pre (pair (seg X Y t) Z) 1 Cash.Proof.eps
   have q72 := @Cash.Proof.cLeaf (Scale.R g) q5 q71 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normNat _ _ 2) q6 (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL _ _ _) rfl)) q72
   let q74 := Cash.Proof.pre t 1 (Cash.Proof.pre (norm Y) 2 Cash.Proof.eps)
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   let q76 := Cash.Proof.leaf ⟨0, 2, 0⟩ q71
   let q77 := Cash.Proof.node q75 q76
   let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   have q79 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q75 q76) (@Cash.Proof.aj (Scale.R g) q5 q77 q78)
   let q80 := Cash.Proof.node q77 q78
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q30)
   have q82 := Cash.Proof.left0 _ _ _ _ _ q79 (@Cash.Proof.aj (Scale.R g) q5 q80 q81)
   let q83 := Cash.Proof.pre (norm Z) 2 Cash.Proof.eps
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   let q87 := Cash.Proof.node q85 q86
   let q88 := Cash.Proof.node q84 q87
   have q89 := @Cash.Proof.aj (Scale.R g) q5 q88 (Cash.Proof.node q80 q81)
   have q90 := Cash.Proof.normSub _ _ _ _ _ q70 q73 (Cash.Proof.left1 _ _ _ _ _ q82 q89)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q7) rfl
   have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q5 2) (@Cash.Proof.normAtom (Scale.R g) q5 (pair X Z)) q91
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q86 q84 _ (Cash.Proof.powDouble _ _ _ _ q27 q29) (Cash.Proof.powDouble _ _ _ _ q67 q69) (@Cash.Proof.ajs _ _ q86 q84)) (Cash.Proof.normNeg _ _ _ q92 q93)
     (@Cash.Proof.aj _ _ _ _)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q7) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q83) rfl
   have q97 := Cash.Proof.mulR _ _ _ _ _ _ q96 q31 (@Cash.Proof.aj (Scale.R g) q5 q84 q86)
   let q98 := Cash.Proof.node q84 q86
   let q99 := Cash.Proof.leaf ⟨0, 2, 0⟩ q7
   have q100 := Cash.Proof.mulR _ _ _ _ _ _ q97 q95 (@Cash.Proof.aj (Scale.R g) q5 q98 q99)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q9 rfl
   have q102 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q5 q83)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 rfl
   have q104 := Cash.Proof.mulR _ _ _ _ _ _ q103 q33 (@Cash.Proof.ajs _ _ _ q81)
   let q105 := Cash.Proof.pre t 1 q83
   let q106 := Cash.Proof.leaf ⟨2, 0, 0⟩ q18
   have q107 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.node q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105)) q106
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q100 (Cash.Proof.mulR _ _ _ _ _ _ q104 q101 q107) (@Cash.Proof.both _ _ q98 q99 q106 _ _ _ _ (@Cash.Proof.aj _ _ q98 q106) (@Cash.Proof.right1 _ _ q81 _ q99 _ _ (@Cash.Proof.aj _ _ q99 _)
     (@Cash.Proof.aj _ _ q81 _)) (@Cash.Proof.aj _ _ _ _))
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q5 q13) rfl
   have q110 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q5 2) (@Cash.Proof.normAtom (Scale.R g) q5 (pair Y Z)) q109
   have q111 := @Cash.Proof.cLeaf (Scale.R g) q5 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q112 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ q84 _ (Cash.Proof.powDouble _ _ _ _ q36 q38) (Cash.Proof.powDouble _ _ _ _ q67 q69) (@Cash.Proof.ajs _ _ _ q84)) (Cash.Proof.normNeg _ _ _ q110 q111)
     (@Cash.Proof.left1 _ _ q84 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q84 _))
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q14 rfl
   have q115 := Cash.Proof.mulR _ _ _ _ _ _ q114 q40 (@Cash.Proof.aj _ _ _ q75)
   let q116 := Cash.Proof.leaf ⟨0, 2, 0⟩ q20
   let q117 := Cash.Proof.node q116 q75
   have q118 := @Cash.Proof.ajs (Scale.R g) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q105) q117
   have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 t) q112 (Cash.Proof.mulR _ _ _ _ _ _ q113 q115 q118)
   have q120 := @Cash.Proof.cLeaf (Scale.R g) q5 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q121 := Cash.Proof.left1 _ _ _ _ _ q120 (@Cash.Proof.azr (Scale.R g) q5 q99)
   have q122 := Cash.Proof.left1 _ _ _ _ _ q121 (@Cash.Proof.aj (Scale.R g) q5 q81 q99)
   let q123 := Cash.Proof.node q81 q99
   have q124 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.aj (Scale.R g) q5 q117 q123)
   have q125 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node q98 q106) (Cash.Proof.node q117 q123)
   have q126 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q46 q94 q108) q119 (Cash.Proof.left1 _ _ _ _ _ q124 q125)
   have q127 := @Cash.Proof.left1 (Scale.R g) _ q84 q86 q85 q87 q88 (@Cash.Proof.ajs (Scale.R g) q5 q86 q85) (@Cash.Proof.aj (Scale.R g) q5 q84 q87)
   let q128 := Cash.Proof.node q88 q106
   have q129 := @Cash.Proof.left0 (Scale.R g) _ q98 q106 q85 q88 q128 q127 (@Cash.Proof.aj (Scale.R g) q5 q88 q106)
   let q130 := Cash.Proof.node q75 q78
   have q131 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q5 q75 q78) (@Cash.Proof.aj (Scale.R g) q5 q116 q130)
   let q132 := Cash.Proof.node q116 q130
   have q133 := Cash.Proof.left0 _ _ _ _ _ q131 (@Cash.Proof.aj (Scale.R g) q5 q132 q123)
   have q134 := @Cash.Proof.aj (Scale.R g) q5 q128 (Cash.Proof.node q132 q123)
   have q135 := Cash.Proof.normSub _ _ _ _ _ q126 (Cash.Proof.normNeg _ _ _ q60 q65) (Cash.Proof.both _ _ _ _ _ _ _ q129 q133 q134)
   have q136 := @Cash.Proof.cLeaf (Scale.R g) q5 q18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q137 := @Cash.Proof.cLeaf (Scale.R g) q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf (Scale.R g) q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf (Scale.R g) q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q138 q139 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q137 q140 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q136 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q143 := @Cash.Proof.cLeaf (Scale.R g) q5 q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf (Scale.R g) q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @Cash.Proof.cLeaf (Scale.R g) q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q144 q145 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q143 q146 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q148 := @Cash.Proof.cLeaf (Scale.R g) q5 (Cash.Proof.pre t 1 q30) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q149 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q148 q149 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q147 q150 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q142 q151 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q153 := @Cash.Proof.left0 (Scale.R g) _ q75 q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) Cash.Proof.z q76 q144 (@Cash.Proof.azl (Scale.R g) q5 q76)
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q153 q145 (@Cash.Proof.azr (Scale.R g) q5 q76)
   let q155 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
   have q156 := Cash.Proof.right1 _ _ _ _ _ q154 (@Cash.Proof.aj (Scale.R g) q5 q155 q76)
   let q157 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   have q158 := Cash.Proof.right0 _ _ _ _ _ q148 (@Cash.Proof.azl (Scale.R g) q5 q157)
   let q159 := Cash.Proof.node q155 q76
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ q156 q158 (@Cash.Proof.aj (Scale.R g) q5 q159 q157)
   let q161 := Cash.Proof.leaf ⟨0, 2, 0⟩ q18
   have q162 := Cash.Proof.right0 _ _ _ _ _ q141 (@Cash.Proof.azl (Scale.R g) q5 q161)
   have q163 := @Cash.Proof.aj (Scale.R g) q5 q161 (Cash.Proof.node q159 q157)
   have q164 := Cash.Proof.normSub _ _ _ _ _ q90 (Cash.Proof.normNeg _ _ _ q135 q152) (Cash.Proof.both _ _ _ _ _ _ _ q162 q160 q163)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q18) rfl
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q7) rfl
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q20) rfl
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q5 q71) rfl
   have q170 := Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj _ _ _ _)
   have q171 := @Cash.Proof.aj (Scale.R g) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q71)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q166 (Cash.Proof.mulL _ _ _ _ _ _ q170 q167 q171) (@Cash.Proof.aj _ _ _ _)
   have q174 := @Cash.Proof.cLeaf (Scale.R g) q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := @Cash.Proof.cLeaf (Scale.R g) q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := @Cash.Proof.cLeaf (Scale.R g) q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := @Cash.Proof.cLeaf (Scale.R g) q5 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q176 q177 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q179 := Cash.Proof.both _ _ _ _ _ _ _ q178 q175 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q174 q179 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   have q182 := fun (q1 : ¬(1 - t) * norm X ^ 2 + t * norm Y ^ 2 - q2 + norm Z ^ 2 - 2 * pair (seg X Y t) Z ≤ (1 - t) * (norm X ^ 2 + norm Z ^ 2 - 2 * pair X Z) + t * (norm Y ^ 2 + norm Z ^ 2 - 2 * pair Y Z) - q2) =>
     have q165 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q164 (@Cash.Proof.negLE _ _ _ _ q1) :); have q173 := (Cash.Proof.hmul _ _ _ _ _ q165 (@Cash.Proof.hpos (Scale.R g) q5 (⟨1, 0, 1⟩) rfl) q172 :);
     have q181 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q173 q180 :); (Cash.Proof.hfalse q181 :)
   exact Classical.byContradiction q182)

theorem d_seg_diag :
    (X.seg Y t).d (Z.seg W t) ≤ (1-t)*X.d Z + t*Y.d W := by
  rw [seg_eq _ _ h k,seg_eq _ _ h k]
  exact (d_add ..).trans (by simp [max_eq_left h,max_eq_left (sub_nonneg.mpr k)])

theorem d_seg :
    (X.seg Y t).d Z ≤ (1-t)*X.d Z + t*Y.d Z := by simpa using X.d_seg_diag Y Z Z h k

theorem d_seg_same {s : g.R} (p : 0 ≤ s) (q : s ≤ 1) :
    (X.seg Y t).d (X.seg Y s) = |t-s| * X.d Y := by
  apply (sq_eq_sq₀ (d_nonneg ..) (by (set_option backward.isDefEq.respectTransparency false in
                                      have qq2 := @Scale.instIsStrictOrderedRingR g
                                      let qq3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq2 }
                                      have qq4 := And.left (@Cash.Rules.abs_rule (Scale.R g) qq3 (t - s))
                                      have qq5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                                        (@Cash.Proof.azr _ _ _)) qq4
                                      have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) qq3) (@Cash.Proof.azl (Scale.R g) qq3 Cash.Proof.z)
                                      have qq7 := @Cash.Proof.azr (Scale.R g) qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
                                      have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq3 (d X Y)) qq6 qq7
                                      have qq9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 (@d_nonneg g A V X Y)
                                      have qq10 := @Cash.Proof.epsL (Scale.R g) qq3 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)
                                      have qq11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (|t - s|) _ _ _ 1 qq10) rfl
                                      have qq12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq3 (|t - s|)) (@Cash.Proof.normAtom (Scale.R g) qq3 (d X Y)) qq11
                                      have qq13 := @Cash.Proof.cLeaf (Scale.R g) qq3 (Cash.Proof.pre |t - s| 1 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have qq14 := @Cash.Proof.azl (Scale.R g) qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |t - s| 1 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)))
                                      have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) qq3) (Cash.Proof.normNeg _ _ _ qq12 qq13) qq14
                                      have qq18 := fun (qq1 : ¬0 ≤ |t - s| * d X Y) => have qq16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq15 (Cash.Proof.negLE _ _ _ qq1) :); have qq17 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                        (Cash.Proof.hmul _ _ _ _ _ qq5 qq9 qq11) qq16 qq13 :); (Cash.Proof.hfalse qq17 :)
                                      exact Classical.byContradiction qq18))).mp
  rw [mul_pow,sq_abs]
  (suffices qqq0 : ∀ (x12 : Scale.R g), ∀ (x13 : Scale.R g), @Eq (Scale.R g) (((1 - min (max t 0) 1) * x12 + min (max t 0) 1 * x13 - ((1 - min (max s 0) 1) * x12 + min (max s 0) 1 * x13)) ^ 2) (@HMul.hMul (Scale.R g) (Scale.R g)
     (Scale.R g) _ (@HPow.hPow (Scale.R g) ℕ (Scale.R g) (@instHPow (Scale.R g) ℕ (@NPow.toPow (Scale.R g) Scale.instFieldR.toDivisionRing.toNPow)) (t - s) 2) ((x12 - x13) ^ 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have qq2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair X Y (joint X Y)
      have qq3 := Joint.stat_mul _ ((t - s) ^ 2 :) (Joint.stat_d _ qq1 qq2)
      have qq6 := fun (qq4 : Scale.R g) (qq5 : Scale.R g) => qqq0 qq4 qq5
      exact Joint.stat_eq _ (@Joint.stat_d g A V X Y _ _ _ _ _ (@Joint.rep_seg g A V X Y _ X Y _ _ t (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _)) (@Joint.rep_seg g A V X Y _ X Y _ _ s
        (@Joint.rep_X g _ _ _ _ _ _ _ X Y _) (@Joint.rep_Y g _ _ _ _ _ _ _ X Y _))) qq3 (@Joint.last _ A V X Y (joint X Y) _ qq6)); intro _ _)
  rw [max_eq_left h,min_eq_left k,max_eq_left p,min_eq_left q]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 := ((1 - t) * qqi1 + t * qqi2 - ((1 - s) * qqi1 + s * qqi2)) ^ 2
   let qq3 := (t - s) ^ 2 * (qqi1 - qqi2) ^ 2
   have qq5 := @Scale.instIsStrictOrderedRingR g
   let qq6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq5 }
   let qq7 := Cash.Proof.pre s 1 Cash.Proof.eps
   have qq8 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 s) qq8
   have qq10 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
   have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 t) qq9 qq10
   have qq12 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq12 rfl
   have qq14 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq7)
   have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq14 rfl
   have qq16 := Cash.Proof.mulR _ _ _ _ _ _ qq13 qq15 (@Cash.Proof.aj _ _ _ _)
   have qq17 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq17 rfl
   have qq19 := Cash.Proof.preB s _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq19 rfl
   have qq21 := Cash.Proof.mulR _ _ _ _ _ _ qq18 qq20 (@Cash.Proof.ajs _ _ _ _)
   let qq22 := Cash.Proof.pre s 2 Cash.Proof.eps
   have qq23 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq22)
   have qq24 := @Cash.Proof.aLeaf (Scale.R g) qq6 (Cash.Proof.pre t 1 qq7) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq25 := Cash.Proof.both _ _ _ _ _ _ _ qq23 qq24 (@Cash.Proof.aj _ _ _ _)
   have qq26 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ qq6 _ _ qq11) (Cash.Proof.mulL _ _ _ _ _ _ qq16 qq21 qq25)
   let qq27 := Cash.Proof.pre qqi2 1 Cash.Proof.eps
   have qq28 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qqi2) qq28
   let qq30 := Cash.Proof.pre qqi1 1 Cash.Proof.eps
   let qq31 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
   have qq32 := @Cash.Proof.ajs (Scale.R g) qq6 qq31 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27)
   have qq33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 qqi1) qq29 qq32
   have qq34 := Cash.Proof.preB qqi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
   have qq36 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq27)
   have qq37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq36 rfl
   have qq38 := Cash.Proof.mulR _ _ _ _ _ _ qq35 qq37 (@Cash.Proof.aj _ _ _ _)
   have qq39 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq27)
   have qq40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq39 rfl
   have qq41 := Cash.Proof.preB qqi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 Cash.Proof.eps)
   have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
   have qq43 := Cash.Proof.mulR _ _ _ _ _ _ qq40 qq42 (@Cash.Proof.ajs _ _ _ _)
   have qq44 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qqi2 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qqi1 2 Cash.Proof.eps))
   let qq45 := Cash.Proof.pre qqi1 1 qq27
   have qq46 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq45 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq47 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq46 (@Cash.Proof.aj _ _ _ _)
   have qq48 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq33) (Cash.Proof.mulL _ _ _ _ _ _ qq38 qq43 qq47)
   have qq49 := @Cash.Proof.epsL (Scale.R g) qq6 (Cash.Proof.pre qqi2 2 Cash.Proof.eps)
   have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 2 qq49) rfl
   have qq51 := Cash.Proof.preR qqi2 _ _ _ 2 (@Cash.Proof.epsR (Scale.R g) qq6 qq22)
   have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
   have qq53 := Cash.Proof.mulL _ _ _ _ _ _ qq50 qq52 (@Cash.Proof.ajs _ _ _ _)
   have qq54 := Cash.Proof.preR qqi2 _ _ _ 2 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq54) rfl
   have qq56 := Cash.Proof.mulL _ _ _ _ _ _ qq53 qq55 (@Cash.Proof.aj _ _ _ _)
   have qq57 := @Cash.Proof.epsL (Scale.R g) qq6 (Cash.Proof.pre qqi1 2 Cash.Proof.eps)
   have qq58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 2 qq57) rfl
   have qq59 := Cash.Proof.preR qqi1 _ _ _ 2 (@Cash.Proof.epsR (Scale.R g) qq6 qq22)
   have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
   have qq61 := Cash.Proof.mulL _ _ _ _ _ _ qq58 qq60 (@Cash.Proof.ajs _ _ _ _)
   have qq62 := Cash.Proof.preR qqi1 _ _ _ 2 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq63 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq62) rfl
   have qq64 := Cash.Proof.mulL _ _ _ _ _ _ qq61 qq63 (@Cash.Proof.ajs _ _ _ _)
   have qq65 := Cash.Proof.mulR _ _ _ _ _ _ qq56 qq64 (@Cash.Proof.ajs _ _ _ _)
   have qq66 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) qq6 qq45)
   have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq66 rfl
   have qq68 := Cash.Proof.preR qqi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq22)
   have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preR qqi1 _ _ _ 1 qq68) rfl
   have qq70 := Cash.Proof.mulL _ _ _ _ _ _ qq67 qq69 (@Cash.Proof.aj _ _ _ _)
   have qq71 := Cash.Proof.preR qqi2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq72 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preR qqi1 _ _ _ 1 qq71)
   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) qq72 rfl
   have qq74 := Cash.Proof.mulL _ _ _ _ _ _ qq70 qq73 (@Cash.Proof.ajs _ _ _ _)
   have qq75 := Cash.Proof.mulR _ _ _ _ _ _ qq65 qq74 (@Cash.Proof.ajs _ _ _ _)
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq6 qq30) rfl
   have qq77 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq30)
   have qq78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq77 rfl
   have qq79 := Cash.Proof.mulL _ _ _ _ _ _ qq76 qq78 (@Cash.Proof.aj _ _ qq31 _)
   have qq80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.normAtom (Scale.R g) qq6 qqi1) qq79
   have qq81 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq27)
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq81 rfl
   have qq83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 t) (@Cash.Proof.normAtom (Scale.R g) qq6 qqi2) qq82
   have qq84 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 qq30)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 qq27))
   have qq85 := @Cash.Proof.aj (Scale.R g) qq6 qq31 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 qq30)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 qq27)))
   have qq86 := Cash.Proof.normAdd _ _ _ _ _ qq80 qq83 (Cash.Proof.left1 _ _ _ _ _ qq84 qq85)
   have qq87 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
   have qq88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq6) qq9 qq87
   have qq89 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq89 rfl
   have qq91 := Cash.Proof.mulL _ _ _ _ _ _ qq76 qq90 (@Cash.Proof.aj _ _ qq31 _)
   have qq92 := Cash.Proof.normMul _ _ _ _ _ qq88 (@Cash.Proof.normAtom (Scale.R g) qq6 qqi1) qq91
   have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
   have qq94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq6 s) (@Cash.Proof.normAtom (Scale.R g) qq6 qqi2) qq93
   let qq95 := Cash.Proof.pre qqi1 1 qq7
   let qq96 := Cash.Proof.pre qqi2 1 qq7
   have qq97 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq95) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq96)
   have qq98 := @Cash.Proof.aj (Scale.R g) qq6 qq31 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq95) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq96))
   have qq99 := Cash.Proof.normAdd _ _ _ _ _ qq92 qq94 (Cash.Proof.left1 _ _ _ _ _ qq97 qq98)
   have qq100 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq101 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq102 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq103 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq102 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq100 qq103 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq105 := Cash.Proof.normSub _ _ _ _ _ qq86 (Cash.Proof.normNeg _ _ _ qq99 qq104) (@Cash.Proof.both _ _ qq31 _ _ _ _ _ _ qq100 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.ajs _ _ _ _)
     (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.azl _ _ _))
   have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi1 _ _ _ 1 1 qq19) rfl
   have qq107 := Cash.Proof.preB qqi1 _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 qq107) rfl
   have qq109 := Cash.Proof.mulR _ _ _ _ _ _ qq106 qq108 (@Cash.Proof.ajs _ _ _ _)
   have qq110 := Cash.Proof.preB qqi1 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq7)
   have qq111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq110) rfl
   have qq112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq41) rfl
   have qq113 := Cash.Proof.mulR _ _ _ _ _ _ qq111 qq112 (@Cash.Proof.aj _ _ _ _)
   let qq114 := Cash.Proof.pre t 1 (Cash.Proof.pre qqi1 2 qq7)
   have qq115 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq114 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq116 := Cash.Proof.pre qqi1 2 qq22
   let qq117 := Cash.Proof.pre t 2 (Cash.Proof.pre qqi1 2 Cash.Proof.eps)
   have qq118 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq116) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq117)
   let qq119 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq114
   let qq120 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq116) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq117)
   have qq121 := Cash.Proof.both _ _ _ _ _ _ _ qq115 qq118 (@Cash.Proof.aj (Scale.R g) qq6 qq119 qq120)
   have qq122 := Cash.Proof.preL qqi1 _ _ _ 1 (Cash.Proof.preR qqi2 _ _ _ 1 qq19)
   have qq123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq122 rfl
   have qq124 := Cash.Proof.preR t _ _ _ 1 (Cash.Proof.preL qqi1 _ _ _ 1 qq71)
   have qq125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq124 rfl
   let qq126 := Cash.Proof.pre qqi1 1 (Cash.Proof.pre qqi2 1 qq22)
   let qq127 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq126
   let qq128 := Cash.Proof.pre t 1 (Cash.Proof.pre qqi1 1 qq96)
   have qq129 := @Cash.Proof.ajs (Scale.R g) qq6 qq127 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq128)
   have qq130 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq96)
   have qq131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq130) rfl
   have qq132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq39) rfl
   have qq133 := Cash.Proof.mulR _ _ _ _ _ _ qq131 qq132 (@Cash.Proof.aj _ _ _ _)
   have qq134 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq135 := Cash.Proof.pre t 2 qq45
   let qq136 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq135
   have qq137 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq128) (Cash.Proof.node qq136 qq127)
   have qq138 := Cash.Proof.both _ _ _ _ _ _ _ qq134 (@Cash.Proof.ajs (Scale.R g) qq6 qq127 qq136) qq137
   have qq139 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq123 qq125 qq129) qq133 qq138
   have qq140 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq109 qq113 qq121) qq139 (@Cash.Proof.ajs _ _ _ _)
   have qq141 := Cash.Proof.preR qqi1 _ _ _ 1 (Cash.Proof.preL qqi2 _ _ _ 1 qq19)
   have qq142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq141 rfl
   have qq143 := Cash.Proof.preR qqi1 _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq96)
   have qq144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 qq143) rfl
   have qq145 := Cash.Proof.preL qqi2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq7)
   have qq146 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preR qqi1 _ _ _ 1 qq145)
   have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq146 rfl
   have qq148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq36) rfl
   have qq149 := Cash.Proof.mulR _ _ _ _ _ _ qq147 qq148 (@Cash.Proof.aj _ _ _ qq136)
   have qq150 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq142 qq144 qq129) qq149 qq138
   have qq151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB qqi2 _ _ _ 1 1 qq19) rfl
   have qq152 := Cash.Proof.preB qqi2 _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R g) qq6 qq7)
   have qq153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 qq152) rfl
   have qq154 := Cash.Proof.mulR _ _ _ _ _ _ qq151 qq153 (@Cash.Proof.aj _ _ _ _)
   have qq155 := Cash.Proof.preB qqi2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) qq6 qq7)
   have qq156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq155) rfl
   have qq157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 qq34) rfl
   have qq158 := Cash.Proof.mulR _ _ _ _ _ _ qq156 qq157 (@Cash.Proof.ajs _ _ _ _)
   let qq159 := Cash.Proof.pre t 1 (Cash.Proof.pre qqi2 2 qq7)
   have qq160 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq159 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq161 := Cash.Proof.pre qqi2 2 qq22
   let qq162 := Cash.Proof.pre t 2 (Cash.Proof.pre qqi2 2 Cash.Proof.eps)
   have qq163 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq161) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq162)
   let qq164 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq161) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq162)
   let qq165 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq159
   have qq166 := Cash.Proof.both _ _ _ _ _ _ _ qq163 qq160 (@Cash.Proof.aj (Scale.R g) qq6 qq164 qq165)
   have qq167 := Cash.Proof.mulR _ _ _ _ _ _ qq150 (Cash.Proof.mulL _ _ _ _ _ _ qq154 qq158 qq166) (@Cash.Proof.aj _ _ _ _)
   have qq168 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq128 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq169 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq135 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq170 := @Cash.Proof.aLeaf (Scale.R g) qq6 qq126 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq171 := Cash.Proof.both _ _ _ _ _ _ _ qq169 qq170 (@Cash.Proof.aj _ _ _ _)
   let qq172 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq128
   let qq173 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ qq135) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq126)
   have qq174 := Cash.Proof.both _ _ _ _ _ _ _ qq168 qq171 (@Cash.Proof.aj (Scale.R g) qq6 qq172 qq173)
   let qq175 := Cash.Proof.node qq119 qq120
   let qq176 := Cash.Proof.node qq164 qq165
   have qq177 := @Cash.Proof.aj (Scale.R g) qq6 (Cash.Proof.node qq172 qq173) (Cash.Proof.node qq175 qq176)
   have qq178 := Cash.Proof.both _ _ _ _ _ _ _ qq174 (@Cash.Proof.aj (Scale.R g) qq6 qq175 qq176) qq177
   have qq179 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ qq105) (Cash.Proof.mulL _ _ _ _ _ _ qq140 qq167 qq178)
   have qq180 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq181 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq182 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq183 := Cash.Proof.both _ _ _ _ _ _ _ qq181 qq182 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq184 := Cash.Proof.both _ _ _ _ _ _ _ qq180 qq183 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq185 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq159 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq186 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq187 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq188 := Cash.Proof.both _ _ _ _ _ _ _ qq186 qq187 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq189 := Cash.Proof.both _ _ _ _ _ _ _ qq188 qq185 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq190 := Cash.Proof.both _ _ _ _ _ _ _ qq184 qq189 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq191 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq128 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq192 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq135 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq193 := @Cash.Proof.cLeaf (Scale.R g) qq6 qq126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq194 := Cash.Proof.both _ _ _ _ _ _ _ qq192 qq193 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq195 := Cash.Proof.both _ _ _ _ _ _ _ qq191 qq194 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq196 := Cash.Proof.both _ _ _ _ _ _ _ qq195 qq190 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z)
   have qq197 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq26 qq48 qq75) (Cash.Proof.normNeg _ _ _ qq179 qq196) qq196
   have qq198 := fun (qq4 : Cash.Proof.cmp Cash.Proof.Kind.gt qq2 qq3) => Cash.Proof.certify _ _ _ _ qq197 qq4
   have qq201 := fun (qq199 : Cash.Proof.cmp Cash.Proof.Kind.gt qq3 qq2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ qq2 qq3 _ _ _ qq179 (@Cash.Proof.normNeg _ _ qq3 _ _
     (Cash.Proof.normMul _ _ _ _ _ qq26 qq48 qq75) qq196) qq196) qq199
   have qq204 := @Cash.Proof.mzl (Scale.R g) qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq205 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R g) qq6) qq204
   have qq207 := fun (qq203 : Cash.Proof.Holds (K := Scale.R g) Cash.Proof.Kind.gt Cash.Proof.z) => have qq206 := (Cash.Proof.hadd _ _ _ _ _ qq203 qq205 (@Cash.Proof.azl (Scale.R g) qq6 Cash.Proof.z) :); (Cash.Proof.hfalse qq206 :)
   have qq209 := fun (qq1 : ¬qq2 = qq3) => have qq202 := (Or.imp qq198 qq201 (Cash.Proof.neCases _ _ _ qq1) :); have qq208 := (Cash.Proof.hadd _ _ _ _ _ (Or.resolve_left qq202 qq207) (@Cash.Proof.hz (Scale.R g) qq6) (@Cash.Proof.azl
     (Scale.R g) qq6 Cash.Proof.z) :); (Cash.Proof.hfalse qq208 :)
   exact Classical.byContradiction qq209)

theorem d_seg_start : (X.seg Y t).d X = t * X.d Y := by
  simpa [abs_of_nonneg h] using X.d_seg_same Y h k (s := 0) le_rfl zero_le_one

theorem d_seg_end : (X.seg Y t).d Y = (1-t) * X.d Y := by
  rw [seg_comm,Y.d_seg_start X (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Scale.instIsStrictOrderedRingR g
                                    let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                    have q4 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 t) q4
                                    have q6 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                    have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q5 q6
                                    have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 k
                                    have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                    have q12 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
                                    have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q7 q11) q12
                                    have q16 := fun (q1 : ¬0 ≤ 1 - t) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q14 q11) :)
                                    exact Classical.byContradiction q16)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q2 := @Scale.instIsStrictOrderedRingR g
                                                                               let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                                                                               have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                                                                               have q5 := @Cash.Proof.azr (Scale.R g) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                                               have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 t) q4 q5
                                                                               have q7 := @Cash.Proof.cLeaf (Scale.R g) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Scale.R g) q3) q7
                                                                               have q9 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                                                                               have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom
                                                                                 (Scale.R g) q3 t) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q8 (Cash.Proof.left0 _ _ _ _ _ q7 q9)
                                                                               have q12 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q14 := fun (q1 : ¬1 - t ≤ 1) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                 have q13 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 h) q11 q12 :); (Cash.Proof.hfalse q13 :)
                                                                               exact Classical.byContradiction q14)),Y.d_comm X]

/-- Joint convexity with a length defect. -/
theorem d_seg_diag_sq_gap :
    (X.seg Y t).d (Z.seg W t) ^ 2 ≤
      (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 - t*(1-t)*(X.d Y - Z.d W)^2 := by
  have f :=
    X.d_seg_sq Y (Z.seg W t) h k
  have f₁ := mul_le_mul_of_nonneg_left (Z.d_seg_sq W X h k) (sub_nonneg.mpr k)
  have f₂ := mul_le_mul_of_nonneg_left (Z.d_seg_sq W Y h k) h
  have f₃ := mul_le_mul_of_nonneg_left (X.d_quad Y Z W) (mul_nonneg h (sub_nonneg.mpr k))
  simp only [d_comm] at f f₁ f₂ f₃ ⊢
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (seg X Y t) (seg Z W t)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.epsR (Scale.R g) q4 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
   have q7 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q7 rfl
   have q9 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 Cash.Proof.eps))
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) (@Cash.Proof.normSub _ _ _ t _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ t _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t)
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q6 q8 q9)
   have q11 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Z))
   have q12 := Cash.Proof.preB (d X Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y W))
   have q15 := Cash.Proof.preB (d Y W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   let q17 := Cash.Proof.pre (d X Z) 2 Cash.Proof.eps
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   let q19 := Cash.Proof.pre (d Y W) 2 Cash.Proof.eps
   have q20 := @Cash.Proof.ajs (Scale.R g) q4 q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
   have q21 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q11 q13) (Cash.Proof.powDouble _ _ _ _ q14 q16) q20
   have q22 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q22 rfl
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q4 2) (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q23
   let q25 := Cash.Proof.pre (d Z W) 1 Cash.Proof.eps
   have q26 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q25)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ q24 (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q27
   have q29 := Cash.Proof.normAdd _ _ _ _ _ q21 q28 (@Cash.Proof.aj _ _ _ _)
   have q30 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q19)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   have q32 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q17)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q31 q33 (@Cash.Proof.ajs _ _ _ _)
   let q35 := Cash.Proof.pre (d X Y) 1 q25
   have q36 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q35)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q36 rfl
   let q38 := Cash.Proof.pre t 2 q17
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q40 := Cash.Proof.pre t 2 q19
   let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   let q42 := Cash.Proof.pre t 2 q35
   let q43 := Cash.Proof.leaf ⟨0, 2, 0⟩ q42
   have q44 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q39 q41) q43
   have q45 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q19)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   have q47 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q17)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.mulR _ _ _ _ _ _ q46 q48 (@Cash.Proof.ajs _ _ _ _)
   have q50 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q35)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q50 rfl
   let q52 := Cash.Proof.pre t 1 q17
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   let q54 := Cash.Proof.pre t 1 q19
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   let q56 := Cash.Proof.pre t 1 q35
   let q57 := Cash.Proof.leaf ⟨2, 0, 0⟩ q56
   have q58 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q53 q55) q57
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q34 q37 q44) (Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q58) (@Cash.Proof.aj _ _ _ _)
   have q60 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X W))
   have q61 := Cash.Proof.preB (d X W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   have q63 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Y Z))
   have q64 := Cash.Proof.preB (d Y Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   let q66 := Cash.Proof.pre (d X W) 2 Cash.Proof.eps
   let q67 := Cash.Proof.pre (d Y Z) 2 Cash.Proof.eps
   have q68 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
   have q69 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q60 q62) (Cash.Proof.powDouble _ _ _ _ q63 q65) q68
   have q70 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q66)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
   have q72 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q67)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q74 := Cash.Proof.mulR _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs _ _ _ _)
   have q75 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q66)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q67)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   have q79 := Cash.Proof.mulR _ _ _ _ _ _ q76 q78 (@Cash.Proof.ajs _ _ _ _)
   let q80 := Cash.Proof.pre t 2 q67
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
   let q82 := Cash.Proof.pre t 2 q66
   let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   let q84 := Cash.Proof.pre t 1 q67
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q86 := Cash.Proof.pre t 1 q66
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   have q88 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q81 q83) (Cash.Proof.node q85 q87)
   have q89 := Cash.Proof.normMul _ _ _ _ _ q10 q69 (Cash.Proof.mulL _ _ _ _ _ _ q74 q79 q88)
   have q90 := @Cash.Proof.cLeaf (Scale.R g) q4 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := @Cash.Proof.cLeaf (Scale.R g) q4 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q93 := @Cash.Proof.cLeaf (Scale.R g) q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf (Scale.R g) q4 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 q95 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   let q99 := Cash.Proof.node q98 q39
   have q100 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q39 q98) (@Cash.Proof.aj (Scale.R g) q4 q99 q41)
   let q101 := Cash.Proof.node q97 q43
   let q102 := Cash.Proof.node q99 q41
   have q103 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q43 q97) q100 (@Cash.Proof.aj (Scale.R g) q4 q101 q102)
   let q104 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   let q106 := Cash.Proof.node q53 q105
   have q107 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q53 q105) (@Cash.Proof.aj (Scale.R g) q4 q106 q55)
   let q108 := Cash.Proof.node q104 q57
   let q109 := Cash.Proof.node q106 q55
   have q110 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q57 q104) q107 (@Cash.Proof.aj (Scale.R g) q4 q108 q109)
   have q111 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q101 q102) (Cash.Proof.node q108 q109)
   have q112 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q10 q29 q59) (Cash.Proof.normNeg _ _ _ q89 q96) (Cash.Proof.both _ _ _ _ _ _ _ q103 q110 q111)
   have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q112 f₃
   have q114 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) q114
   have q116 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) q4) q115 q116
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q67) rfl
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 rfl
   have q120 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) q104
   have q121 := Cash.Proof.normMul _ _ _ _ _ q117 (Cash.Proof.powDouble _ _ _ _ q63 q65) (Cash.Proof.mulL _ _ _ _ _ _ q118 q119 q120)
   have q122 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) (Cash.Proof.powDouble _ _ _ _ q14 q16) q46
   have q123 := Cash.Proof.normAdd _ _ _ _ _ q121 q122 (@Cash.Proof.left1 _ _ _ q104 q55 _ _ (@Cash.Proof.aj _ _ q104 q55) (@Cash.Proof.aj _ _ _ _))
   have q124 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W))
   have q125 := Cash.Proof.preB (d Z W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   let q127 := Cash.Proof.pre (d Z W) 2 Cash.Proof.eps
   have q128 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q127)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q128 rfl
   have q130 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q127)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := Cash.Proof.mulL _ _ _ _ _ _ q129 q131 (@Cash.Proof.aj _ _ _ _)
   have q133 := Cash.Proof.normMul _ _ _ _ _ q10 (Cash.Proof.powDouble _ _ _ _ q124 q126) q132
   let q134 := Cash.Proof.pre t 2 q127
   have q135 := @Cash.Proof.cLeaf (Scale.R g) q4 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q136 := Cash.Proof.pre t 1 q127
   have q137 := @Cash.Proof.cLeaf (Scale.R g) q4 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := Cash.Proof.both _ _ _ _ _ _ _ q135 q137 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q139 := Cash.Proof.normSub _ _ _ _ _ q123 (Cash.Proof.normNeg _ _ _ q133 q138) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.left0 _ _ q104 q55 _ _ _ (@Cash.Proof.aj _ _ q104 _)
     (@Cash.Proof.aj _ _ _ q55)) (@Cash.Proof.aj _ _ _ _))
   have q140 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 q19)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q140 rfl
   have q142 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 q67)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q142 rfl
   have q144 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 q127)
   have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q144 rfl
   have q146 := Cash.Proof.mulR _ _ _ _ _ _ q143 q145 (@Cash.Proof.aj _ _ q81 _)
   let q147 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   let q148 := Cash.Proof.node q81 q147
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q150 := Cash.Proof.mulR _ _ _ _ _ _ q146 q141 (@Cash.Proof.aj (Scale.R g) q4 q148 q149)
   have q151 := Cash.Proof.preB t _ _ _ 1 2 (@Cash.Proof.epsL (Scale.R g) q4 q127)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
   have q153 := Cash.Proof.mulR _ _ _ _ _ _ q152 q78 (@Cash.Proof.ajs _ _ _ q85)
   let q154 := Cash.Proof.pre t 3 q127
   let q155 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q156 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q85 q155) (Cash.Proof.node q148 q149)
   have q157 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) q139 (Cash.Proof.mulR _ _ _ _ _ _ q153 q150 q156)
   have q158 := Cash.Proof.preB (d Y (seg Z W t)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
   have q160 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q159
   have q161 := @Cash.Proof.epsL (Scale.R g) q4 (Cash.Proof.pre (d Y (seg Z W t)) 2 Cash.Proof.eps)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q161) rfl
   have q163 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) q160 q162
   let q164 := Cash.Proof.pre t 1 (Cash.Proof.pre (d Y (seg Z W t)) 2 Cash.Proof.eps)
   have q165 := @Cash.Proof.cLeaf (Scale.R g) q4 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := Cash.Proof.normSub _ _ _ _ _ q157 (Cash.Proof.normNeg _ _ _ q163 q165) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q85 q155 _ _ _ (@Cash.Proof.aj _ _ q85 _) (@Cash.Proof.aj _ _ _ q155)) (@Cash.Proof.aj _ _ _ _))
   have q167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q166 f₂
   have q168 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 t) (Cash.Proof.powDouble _ _ _ _ q60 q62) q76
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q17) rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   have q171 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj _ _ q18 _)
   have q172 := Cash.Proof.normMul _ _ _ _ _ q117 (Cash.Proof.powDouble _ _ _ _ q11 q13) q171
   let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   let q174 := Cash.Proof.node q173 q87
   have q175 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q173 q87) (@Cash.Proof.aj (Scale.R g) q4 q18 q174)
   have q176 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q172 q168 q175) (Cash.Proof.normNeg _ _ _ q133 q138) (@Cash.Proof.both _ _ q18 q174 _ _ _ _ _ (@Cash.Proof.aj _ _ q18 _) (@Cash.Proof.ajs _ _ q174 _)
     (@Cash.Proof.aj _ _ _ _))
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q136) rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q52) rfl
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q86) rfl
   have q180 := Cash.Proof.mulR _ _ _ _ _ _ q178 q179 (@Cash.Proof.aj (Scale.R g) q4 q173 q87)
   let q181 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q182 := Cash.Proof.mulR _ _ _ _ _ _ q177 q180 (@Cash.Proof.aj (Scale.R g) q4 q181 q174)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q134) rfl
   have q184 := Cash.Proof.mulR _ _ _ _ _ _ q169 q183 (@Cash.Proof.aj _ _ q18 _)
   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   let q186 := Cash.Proof.node q18 q185
   have q187 := @Cash.Proof.aj (Scale.R g) q4 q186 (Cash.Proof.node q181 q174)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q144 rfl
   have q189 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 q17)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   have q191 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 q66)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q191 rfl
   have q193 := Cash.Proof.mulR _ _ _ _ _ _ q190 q192 (@Cash.Proof.ajs _ _ _ q83)
   let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q195 := Cash.Proof.node q83 q194
   have q196 := Cash.Proof.mulR _ _ _ _ _ _ q188 q193 (@Cash.Proof.aj (Scale.R g) q4 q185 q195)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q151 rfl
   have q198 := Cash.Proof.mulR _ _ _ _ _ _ q170 q197 (@Cash.Proof.ajs _ _ q173 _)
   let q199 := Cash.Proof.leaf ⟨0, 1, 0⟩ q154
   have q200 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.node q199 q173) (Cash.Proof.node q185 q195)
   have q201 := @Cash.Proof.aLeaf (Scale.R g) q4 q52 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q202 := Cash.Proof.leaf ⟨0, 2, 0⟩ q52
   have q203 := Cash.Proof.right1 _ _ _ _ _ q201 (@Cash.Proof.aj (Scale.R g) q4 q199 q202)
   let q204 := Cash.Proof.node q199 q202
   have q205 := Cash.Proof.left0 _ _ _ _ _ q203 (@Cash.Proof.aj (Scale.R g) q4 q204 q87)
   let q206 := Cash.Proof.node q204 q87
   have q207 := Cash.Proof.left1 _ _ _ _ _ q205 (@Cash.Proof.aj (Scale.R g) q4 q181 q206)
   have q208 := @Cash.Proof.aLeaf (Scale.R g) q4 q134 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q209 := Cash.Proof.leaf ⟨2, 0, 0⟩ q134
   have q210 := Cash.Proof.left1 _ _ _ _ _ q208 (@Cash.Proof.aj (Scale.R g) q4 q18 q209)
   let q211 := Cash.Proof.node q18 q209
   have q212 := Cash.Proof.right0 _ _ _ _ _ q210 (@Cash.Proof.aj (Scale.R g) q4 q211 q195)
   have q213 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q211 q195) (Cash.Proof.node q181 q206)
   have q214 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q184 q182 q187) (Cash.Proof.mulR _ _ _ _ _ _ q198 q196 q200) (Cash.Proof.both _ _ _ _ _ _ _ q212 q207 q213)
   let q215 := Cash.Proof.pre (d X (seg Z W t)) 2 Cash.Proof.eps
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q4 q215) rfl
   have q217 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q215)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q217 rfl
   let q219 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   let q220 := Cash.Proof.pre t 1 q215
   let q221 := Cash.Proof.leaf ⟨0, 1, 0⟩ q220
   have q222 := Cash.Proof.mulL _ _ _ _ _ _ q216 q218 (@Cash.Proof.aj (Scale.R g) q4 q219 q221)
   have q223 := Cash.Proof.normMul _ _ _ _ _ q117 (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL
     (Scale.R g) q4 Cash.Proof.eps)) rfl)) q222
   have q224 := @Cash.Proof.cLeaf (Scale.R g) q4 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := @Cash.Proof.cLeaf (Scale.R g) q4 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q226 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   let q227 := Cash.Proof.leaf ⟨1, 0, 0⟩ q220
   have q228 := @Cash.Proof.both (Scale.R g) _ q219 q221 q226 q227 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q225 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   let q229 := Cash.Proof.node q194 q226
   have q230 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q4 q194 q226) (@Cash.Proof.aj (Scale.R g) q4 q83 q229)
   let q231 := Cash.Proof.node q83 q229
   have q232 := Cash.Proof.left1 _ _ _ _ _ q230 (@Cash.Proof.aj (Scale.R g) q4 q211 q231)
   let q233 := Cash.Proof.node q227 q181
   have q234 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q181 q227) (@Cash.Proof.aj (Scale.R g) q4 q233 q206)
   have q235 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q211 q231) (Cash.Proof.node q233 q206)
   have q236 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q117 q176 q214) (Cash.Proof.normNeg _ _ _ q223 q228) (Cash.Proof.both _ _ _ _ _ _ _ q232 q234 q235)
   have q237 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q236 f₁
   have q238 := @Cash.Proof.aLeaf (Scale.R g) q4 q134 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have q239 := @Cash.Proof.right1 (Scale.R g) _ q18 q209 q147 q185 q186 q238 (@Cash.Proof.aj (Scale.R g) q4 q18 q185)
   let q240 := Cash.Proof.node q81 q186
   have q241 := @Cash.Proof.left1 (Scale.R g) _ q81 q147 q211 q186 q240 q239 (@Cash.Proof.aj (Scale.R g) q4 q81 q186)
   have q242 := @Cash.Proof.aj (Scale.R g) q4 q240 (Cash.Proof.node q231 q149)
   have q243 := Cash.Proof.both _ _ _ _ _ _ _ q241 (@Cash.Proof.ajs (Scale.R g) q4 q149 q231) q242
   let q244 := Cash.Proof.leaf ⟨0, 1, 0⟩ q164
   let q245 := Cash.Proof.node q227 q85
   let q246 := Cash.Proof.node q181 q244
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q4 q85 q227) (@Cash.Proof.ajs (Scale.R g) q4 q244 q181) (@Cash.Proof.aj (Scale.R g) q4 q245 q246)
   have q248 := @Cash.Proof.cLeaf (Scale.R g) q4 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q249 := @Cash.Proof.right0 (Scale.R g) _ q199 q202 q155 Cash.Proof.z q202 q248 (@Cash.Proof.azl (Scale.R g) q4 q202)
   let q250 := Cash.Proof.node q202 q87
   have q251 := @Cash.Proof.right0 (Scale.R g) _ q204 q87 q155 q202 q250 q249 (@Cash.Proof.aj (Scale.R g) q4 q202 q87)
   have q252 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q245 q246) q250
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q243 (Cash.Proof.both _ _ _ _ _ _ _ q247 q251 q252) (@Cash.Proof.aj _ _ _ _)
   have q254 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y))
   have q255 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 rfl
   let q257 := Cash.Proof.pre (d X Y) 2 Cash.Proof.eps
   have q258 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.epsL (Scale.R g) q4 q257)
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q258 rfl
   have q260 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q257)
   have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 rfl
   have q262 := Cash.Proof.mulL _ _ _ _ _ _ q259 q261 (@Cash.Proof.aj _ _ _ _)
   have q263 := Cash.Proof.normMul _ _ _ _ _ q10 (Cash.Proof.powDouble _ _ _ _ q254 q256) q262
   let q264 := Cash.Proof.pre t 2 q257
   have q265 := @Cash.Proof.cLeaf (Scale.R g) q4 q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q266 := Cash.Proof.pre t 1 q257
   have q267 := @Cash.Proof.cLeaf (Scale.R g) q4 q266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q268 := Cash.Proof.both _ _ _ _ _ _ _ q265 q267 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q269 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ q223 q163 (@Cash.Proof.left1 _ _ q219 q221 _ _ _ (@Cash.Proof.aj _ _ q221 _) (@Cash.Proof.aj _ _ q219 _))) (Cash.Proof.normNeg _ _ _ q263 q268)
     (@Cash.Proof.both _ _ q219 _ _ _ _ _ _ (@Cash.Proof.ajs _ _ q219 _) (@Cash.Proof.left1 _ _ q221 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q221 _)) (@Cash.Proof.aj _ _ _ _))
   have q270 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)
   have q271 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   let q273 := Cash.Proof.pre q2 2 Cash.Proof.eps
   have q274 := @Cash.Proof.cLeaf (Scale.R g) q4 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q275 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q270 q272) q274
   have q276 := Cash.Proof.normSub _ _ _ _ _ q269 q275 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ q219 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ q219)) (@Cash.Proof.aj _ _ _ _))
   have q277 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q276 f
   have q278 := @Cash.Proof.cLeaf (Scale.R g) q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q279 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d Z W)) q278
   have q280 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
   have q281 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q279 q280
   have q282 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q25)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q282 rfl
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   have q285 := Cash.Proof.mulR _ _ _ _ _ _ q283 q284 (@Cash.Proof.aj _ _ _ _)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
   have q287 := Cash.Proof.mulR _ _ _ _ _ _ q256 q286 (@Cash.Proof.ajs _ _ _ _)
   have q288 := @Cash.Proof.aLeaf (Scale.R g) q4 q35 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q289 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q257) (Cash.Proof.leaf ⟨1, 0, 0⟩ q127)
   have q290 := Cash.Proof.both _ _ _ _ _ _ _ q288 q289 (@Cash.Proof.aj _ _ _ _)
   have q291 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q281) (Cash.Proof.mulL _ _ _ _ _ _ q287 q285 q290)
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q36 rfl
   have q293 := Cash.Proof.mulR _ _ _ _ _ _ q259 q129 (@Cash.Proof.aj _ _ _ q147)
   let q294 := Cash.Proof.leaf ⟨2, 0, 0⟩ q42
   let q295 := Cash.Proof.leaf ⟨0, 1, 0⟩ q264
   let q296 := Cash.Proof.node q295 q147
   have q297 := Cash.Proof.mulR _ _ _ _ _ _ q292 q293 (@Cash.Proof.aj (Scale.R g) q4 q294 q296)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q50 rfl
   have q299 := Cash.Proof.mulR _ _ _ _ _ _ q261 q131 (@Cash.Proof.ajs _ _ _ _)
   let q300 := Cash.Proof.leaf ⟨0, 2, 0⟩ q56
   let q301 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   let q302 := Cash.Proof.leaf ⟨1, 0, 0⟩ q266
   let q303 := Cash.Proof.node q301 q302
   have q304 := Cash.Proof.mulR _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj (Scale.R g) q4 q300 q303)
   let q305 := Cash.Proof.node q294 q296
   have q306 := @Cash.Proof.aj (Scale.R g) q4 q305 (Cash.Proof.node q300 q303)
   have q307 := Cash.Proof.normMul _ _ _ _ _ q10 q291 (Cash.Proof.mulL _ _ _ _ _ _ q297 q304 q306)
   have q308 := @Cash.Proof.cLeaf (Scale.R g) q4 q42 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q309 := Cash.Proof.both _ _ _ _ _ _ _ q265 q135 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q310 := Cash.Proof.both _ _ _ _ _ _ _ q308 q309 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q311 := @Cash.Proof.cLeaf (Scale.R g) q4 q56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q312 := Cash.Proof.both _ _ _ _ _ _ _ q137 q267 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q313 := Cash.Proof.both _ _ _ _ _ _ _ q311 q312 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q314 := Cash.Proof.both _ _ _ _ _ _ _ q310 q313 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q315 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ q55 _ q172 q122 (@Cash.Proof.left1 _ _ q18 q173 q55 _ _ (@Cash.Proof.aj _ _ q173 q55) (@Cash.Proof.aj _ _ q18 _))) (Cash.Proof.normNeg _ _ _ q307 q314)
     (@Cash.Proof.both _ _ q18 _ _ _ _ _ _ (@Cash.Proof.aj _ _ q18 _) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q316 := @Cash.Proof.cLeaf (Scale.R g) q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := @Cash.Proof.cLeaf (Scale.R g) q4 q42 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q318 := @Cash.Proof.cLeaf (Scale.R g) q4 q264 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q319 := @Cash.Proof.cLeaf (Scale.R g) q4 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q320 := Cash.Proof.both _ _ _ _ _ _ _ q318 q319 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q321 := Cash.Proof.both _ _ _ _ _ _ _ q317 q320 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q322 := Cash.Proof.both _ _ _ _ _ _ _ q316 q321 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q323 := @Cash.Proof.cLeaf (Scale.R g) q4 q56 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q324 := @Cash.Proof.cLeaf (Scale.R g) q4 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q325 := @Cash.Proof.cLeaf (Scale.R g) q4 q266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q326 := Cash.Proof.both _ _ _ _ _ _ _ q324 q325 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q327 := Cash.Proof.both _ _ _ _ _ _ _ q323 q326 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q328 := @Cash.Proof.cLeaf (Scale.R g) q4 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q329 := @Cash.Proof.cLeaf (Scale.R g) q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q330 := Cash.Proof.both _ _ _ _ _ _ _ q328 q329 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q331 := Cash.Proof.both _ _ _ _ _ _ _ q327 q330 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q332 := Cash.Proof.both _ _ _ _ _ _ _ q322 q331 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q333 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q270 q272) (Cash.Proof.normNeg _ _ _ q315 q332) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q335 := @Cash.Proof.cLeaf (Scale.R g) q4 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q336 := Cash.Proof.leaf ⟨1, 0, 0⟩ q264
   have q337 := @Cash.Proof.right0 (Scale.R g) _ q295 q147 q336 Cash.Proof.z q147 q318 (@Cash.Proof.azl (Scale.R g) q4 q147)
   have q338 := Cash.Proof.right1 _ _ _ _ _ q337 (@Cash.Proof.aj (Scale.R g) q4 q294 q147)
   let q339 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   let q340 := Cash.Proof.node q294 q147
   have q341 := Cash.Proof.right1 _ _ _ _ _ q338 (@Cash.Proof.aj (Scale.R g) q4 q339 q340)
   let q342 := Cash.Proof.node q339 q340
   have q343 := Cash.Proof.both _ _ _ _ _ _ _ q335 q341 (@Cash.Proof.azl (Scale.R g) q4 q342)
   have q344 := @Cash.Proof.left0 (Scale.R g) _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q273) q336) q219 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q273) (Cash.Proof.node q339 q305)) q342 (Cash.Proof.node q342 q219) q343
     (@Cash.Proof.aj (Scale.R g) q4 q342 q219)
   have q345 := @Cash.Proof.right1 (Scale.R g) _ q301 q302 (Cash.Proof.leaf ⟨0, 1, 0⟩ q266) Cash.Proof.z q301 q325 (@Cash.Proof.azr (Scale.R g) q4 q301)
   have q346 := Cash.Proof.right1 _ _ _ _ _ q345 (@Cash.Proof.aj (Scale.R g) q4 q300 q301)
   let q347 := Cash.Proof.node q300 q301
   let q348 := Cash.Proof.leaf ⟨1, 0, 0⟩ q164
   have q349 := Cash.Proof.left0 _ _ _ _ _ q346 (@Cash.Proof.aj (Scale.R g) q4 q347 q348)
   let q350 := Cash.Proof.node q347 q348
   have q351 := Cash.Proof.left1 _ _ _ _ _ q349 (@Cash.Proof.aj (Scale.R g) q4 q221 q350)
   let q352 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q353 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.node q221 q350) (Cash.Proof.node q53 q352)
   have q354 := Cash.Proof.both _ _ _ _ _ _ _ q344 (Cash.Proof.right0 _ _ _ _ _ q351 q353) (@Cash.Proof.aj _ _ _ _)
   have q355 := @Cash.Proof.right1 (Scale.R g) _ q294 q147 q185 Cash.Proof.z q294 q319 (@Cash.Proof.azr (Scale.R g) q4 q294)
   have q356 := @Cash.Proof.both (Scale.R g) _ q18 q185 q339 q340 Cash.Proof.z q294 q294 q316 q355 (@Cash.Proof.azl (Scale.R g) q4 q294)
   let q357 := Cash.Proof.node q81 q294
   have q358 := @Cash.Proof.left1 (Scale.R g) _ q81 q186 q342 q294 q357 q356 (@Cash.Proof.aj (Scale.R g) q4 q81 q294)
   have q359 := @Cash.Proof.cLeaf (Scale.R g) q4 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q360 := @Cash.Proof.left1 (Scale.R g) _ q194 q226 q219 Cash.Proof.z q194 q359 (@Cash.Proof.azr (Scale.R g) q4 q194)
   have q361 := @Cash.Proof.left1 (Scale.R g) _ q83 q229 q219 q194 q195 q360 (@Cash.Proof.aj (Scale.R g) q4 q83 q194)
   let q362 := Cash.Proof.node q195 q149
   have q363 := @Cash.Proof.left0 (Scale.R g) _ q231 q149 q219 q195 q362 q361 (@Cash.Proof.aj (Scale.R g) q4 q195 q149)
   have q364 := Cash.Proof.both _ _ _ _ _ _ _ q358 q363 (@Cash.Proof.aj (Scale.R g) q4 q357 q362)
   have q365 := @Cash.Proof.cLeaf (Scale.R g) q4 q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q366 := @Cash.Proof.left0 (Scale.R g) _ q227 q85 q221 Cash.Proof.z q85 q365 (@Cash.Proof.azl (Scale.R g) q4 q85)
   have q367 := @Cash.Proof.right1 (Scale.R g) _ q300 q301 q181 Cash.Proof.z q300 q324 (@Cash.Proof.azr (Scale.R g) q4 q300)
   have q368 := @Cash.Proof.cLeaf (Scale.R g) q4 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q369 := @Cash.Proof.both (Scale.R g) _ q181 q244 q347 q348 q300 Cash.Proof.z q300 q367 q368 (@Cash.Proof.azr (Scale.R g) q4 q300)
   let q370 := Cash.Proof.node q85 q300
   have q371 := @Cash.Proof.both (Scale.R g) _ q245 q246 q221 q350 q85 q300 q370 q366 q369 (@Cash.Proof.aj (Scale.R g) q4 q85 q300)
   have q372 := @Cash.Proof.aLeaf (Scale.R g) q4 q52 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q373 := Cash.Proof.left0 _ _ _ _ _ q372 (@Cash.Proof.aj (Scale.R g) q4 q173 q87)
   let q374 := Cash.Proof.node q174 q352
   have q375 := @Cash.Proof.right0 (Scale.R g) _ q53 q352 q250 q174 q374 q373 (@Cash.Proof.aj (Scale.R g) q4 q174 q352)
   have q376 := Cash.Proof.both _ _ _ _ _ _ _ q371 q375 (@Cash.Proof.aj (Scale.R g) q4 q370 q374)
   have q377 := Cash.Proof.both _ _ _ _ _ _ _ q364 q376 (@Cash.Proof.aj _ _ _ _)
   have q379 := @Cash.Proof.cLeaf (Scale.R g) q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q380 := Cash.Proof.both _ _ _ _ _ _ _ q379 q317 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q381 := @Cash.Proof.cLeaf (Scale.R g) q4 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q382 := @Cash.Proof.cLeaf (Scale.R g) q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q383 := Cash.Proof.both _ _ _ _ _ _ _ q381 q382 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q384 := @Cash.Proof.cLeaf (Scale.R g) q4 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q385 := @Cash.Proof.both (Scale.R g) _ q99 q41 q195 q149 Cash.Proof.z Cash.Proof.z Cash.Proof.z q383 q384 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q386 := @Cash.Proof.both (Scale.R g) _ q101 q102 q357 q362 Cash.Proof.z Cash.Proof.z Cash.Proof.z q380 q385 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q387 := @Cash.Proof.cLeaf (Scale.R g) q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q388 := Cash.Proof.both _ _ _ _ _ _ _ q387 q323 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q389 := @Cash.Proof.cLeaf (Scale.R g) q4 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q390 := @Cash.Proof.cLeaf (Scale.R g) q4 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q391 := Cash.Proof.both _ _ _ _ _ _ _ q389 q390 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q392 := @Cash.Proof.both (Scale.R g) _ q106 q55 q174 q352 Cash.Proof.z Cash.Proof.z Cash.Proof.z q391 q329 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q393 := @Cash.Proof.both (Scale.R g) _ q108 q109 q370 q374 Cash.Proof.z Cash.Proof.z Cash.Proof.z q388 q392 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q394 := Cash.Proof.both _ _ _ _ _ _ _ q386 q393 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q396 := fun (q1 : ¬q2 ^ 2 ≤ (1 - t) * d X Z ^ 2 + t * d Y W ^ 2 - t * (1 - t) * (d X Y - d Z W) ^ 2) => have q334 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q333 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q378 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q167 q237 q253) (Cash.Proof.hadd _ _ _ _ _ q277 q334 q354) q377 :);
     have q395 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q113 q378 q394 :); (Cash.Proof.hfalse q395 :)
   exact Classical.byContradiction q396)

theorem d_seg_diag_sq :
    (X.seg Y t).d (Z.seg W t) ^ 2 ≤ (1-t)*X.d Z ^ 2 + t*Y.d W ^ 2 :=
  (d_seg_diag_sq_gap X Y Z W h k).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg _)))

end

theorem d_sort :
    (X ⊓ Y).d (Z ⊓ W) ^ 2 + (X ⊔ Y).d (Z ⊔ W) ^ 2 ≤ X.d Z ^ 2 + Y.d W ^ 2 := by
  have aux (U U' : V.Pt) :
      (U ⊓ U').norm ^ 2 + (U ⊔ U').norm ^ 2 = U.norm ^ 2 + U'.norm ^ 2 := by
    (suffices q0 : ∀ (x y : Scale.R g), min x y ^ 2 + max x y ^ 2 = x ^ 2 + y ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair U U' (joint U U')
        have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) pair U U' (joint U U')
        have q3 := Joint.stat_add _ (Joint.stat_norm _ (Joint.rep_inf _ q1 q2)) (Joint.stat_norm _ (Joint.rep_sup _ q1 q2))
        have q4 := Joint.stat_add _ (Joint.stat_norm _ q1) (Joint.stat_norm _ q2)
        have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
        exact Joint.stat_eq _ q3 q4 (@Joint.last _ A V U U' (joint U U') _ q7)); intro x y)
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  simp only [d_sq]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := pair (X ⊓ Y) (Z ⊓ W)
   let q4 := pair (X ⊔ Y) (Z ⊔ W)
   have q5 := @Scale.instIsStrictOrderedRingR g
   let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   have q7 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.ajs _ _ _ _)
   let q8 := Cash.Proof.pre (pair X Z) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q10 := Cash.Proof.pre (pair Y W) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.both _ _ _ _ _ _ _ q9 q11 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ _ _)) q12
   let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q18 := Cash.Proof.node q16 q15
   have q19 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q15 q16) (@Cash.Proof.aj (Scale.R g) q6 q17 q18)
   let q20 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q22 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q17 q18) q21
   have q23 := @Cash.Proof.normSub _ q6 _ _ _ _ _ q7 q13 (Cash.Proof.left0 _ _ _ _ _ q19 q22)
   have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (@pair_sort g A V X Z Y W)
   have q25 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm X))
   have q26 := Cash.Proof.preB (norm X) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm Y))
   have q29 := Cash.Proof.preB (norm Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   let q31 := Cash.Proof.pre (norm X) 2 Cash.Proof.eps
   let q32 := Cash.Proof.pre (norm Y) 2 Cash.Proof.eps
   have q33 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
   have q34 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q27) (Cash.Proof.powDouble _ _ _ _ q28 q30) q33
   have q35 := Cash.Proof.preB (norm (X ⊓ Y)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   have q37 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q36
   have q38 := Cash.Proof.preB (norm (X ⊔ Y)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q39
   let q41 := Cash.Proof.pre (norm (X ⊓ Y)) 2 Cash.Proof.eps
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   let q43 := Cash.Proof.pre (norm (X ⊔ Y)) 2 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := Cash.Proof.normAdd _ _ _ _ _ q37 q40 (@Cash.Proof.ajs (Scale.R g) q6 q42 q44)
   have q46 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf (Scale.R g) q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q49 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q45 q48) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 (aux X Y)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q43) rfl
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q41) rfl
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q31) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q32) rfl
   have q55 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q31) (Cash.Proof.leaf ⟨1, 0, 1⟩ q32)
   let q56 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q31) (Cash.Proof.leaf ⟨1, 0, 1⟩ q32)
   have q57 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) q56
   have q58 := Cash.Proof.mulL _ _ _ _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q55) q57
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q51 q58 (@Cash.Proof.aj _ _ _ _)
   have q60 := Cash.Proof.preB (norm (Z ⊓ W)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q61
   let q63 := Cash.Proof.pre (norm (Z ⊓ W)) 2 Cash.Proof.eps
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   have q65 := Cash.Proof.normAdd _ _ _ _ _ q37 q62 (@Cash.Proof.ajs (Scale.R g) q6 q42 q64)
   have q66 := @Cash.Proof.cLeaf (Scale.R g) q6 q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q20) (@Eq.refl Bool true)
   have q68 := @Cash.Proof.normMul (Scale.R g) _ 2 q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q21 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20) (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 q3) q67
   have q69 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q68 q66) (@Cash.Proof.aj _ _ _ _)
   have q70 := Cash.Proof.preB (norm (Z ⊔ W)) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q72 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q71
   let q73 := Cash.Proof.pre (norm (Z ⊔ W)) 2 Cash.Proof.eps
   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
   have q75 := Cash.Proof.normAdd _ _ _ _ _ q40 q72 (@Cash.Proof.aj (Scale.R g) q6 q44 q74)
   have q76 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q14) (@Eq.refl Bool true)
   have q78 := @Cash.Proof.normMul (Scale.R g) _ 2 q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q15 (Cash.Proof.leaf ⟨2, 0, 0⟩ q14) (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 q4) q77
   have q79 := Cash.Proof.normSub _ _ _ _ _ q75 (Cash.Proof.normNeg _ _ _ q78 q76) (@Cash.Proof.left1 _ _ q44 q74 _ _ _ (@Cash.Proof.aj _ _ q74 _) (@Cash.Proof.aj _ _ q44 _))
   let q80 := Cash.Proof.leaf ⟨0, 2, 0⟩ q14
   let q81 := Cash.Proof.node q74 q64
   let q82 := Cash.Proof.node q42 q80
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q64 q74) (@Cash.Proof.aj (Scale.R g) q6 q42 q80) (@Cash.Proof.aj (Scale.R g) q6 q81 q82)
   let q84 := Cash.Proof.node q81 q82
   have q85 := Cash.Proof.right1 _ _ _ _ _ q83 (@Cash.Proof.aj (Scale.R g) q6 q44 q84)
   let q86 := Cash.Proof.leaf ⟨0, 2, 0⟩ q20
   have q87 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q44 q84) q86
   have q88 := Cash.Proof.normAdd _ _ _ _ _ q69 q79 (Cash.Proof.left0 _ _ _ _ _ q85 q87)
   have q89 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm Z))
   have q90 := Cash.Proof.preB (norm Z) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   let q92 := Cash.Proof.pre (norm Z) 2 Cash.Proof.eps
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
   have q94 := @Cash.Proof.ajs (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q93
   have q95 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q27) (Cash.Proof.powDouble _ _ _ _ q89 q91) q94
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q8) rfl
   have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair X Z)) q96
   have q98 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q99 := Cash.Proof.normSub _ _ _ _ _ q95 (Cash.Proof.normNeg _ _ _ q97 q98) (@Cash.Proof.left0 _ _ q93 _ _ _ _ (@Cash.Proof.aj _ _ q93 _) (@Cash.Proof.aj _ _ _ _))
   have q100 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (norm W))
   have q101 := Cash.Proof.preB (norm W) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q6 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   let q103 := Cash.Proof.pre (norm W) 2 Cash.Proof.eps
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q105 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) q104
   have q106 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q30) (Cash.Proof.powDouble _ _ _ _ q100 q102) q105
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) q6 q10) rfl
   have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R g) q6 2) (@Cash.Proof.normAtom (Scale.R g) q6 (pair Y W)) q107
   have q109 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q110 := Cash.Proof.normSub _ _ _ _ _ q106 (Cash.Proof.normNeg _ _ _ q108 q109) (@Cash.Proof.ajs _ _ _ _)
   have q111 := Cash.Proof.normAdd _ _ _ _ _ q99 q110 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q112 := @Cash.Proof.cLeaf (Scale.R g) q6 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q115 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q116 := @Cash.Proof.cLeaf (Scale.R g) q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q118 := @Cash.Proof.cLeaf (Scale.R g) q6 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := Cash.Proof.both _ _ _ _ _ _ _ q117 q118 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q116 q119 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q121 := Cash.Proof.both _ _ _ _ _ _ _ q115 q120 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q114 q121 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q123 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q92) (Cash.Proof.leaf ⟨2, 0, 0⟩ q8)
   have q124 := @Cash.Proof.aj (Scale.R g) q6 q74 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
   let q125 := Cash.Proof.node q74 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
   have q126 := Cash.Proof.left0 _ _ _ _ _ q124 (@Cash.Proof.aj (Scale.R g) q6 q125 q64)
   let q127 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q31) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q103))
   let q128 := Cash.Proof.node q127 q80
   have q129 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q80 q127) (@Cash.Proof.aj (Scale.R g) q6 q42 q128)
   let q130 := Cash.Proof.node q125 q64
   let q131 := Cash.Proof.node q42 q128
   have q132 := Cash.Proof.both _ _ _ _ _ _ _ q126 q129 (@Cash.Proof.aj (Scale.R g) q6 q130 q131)
   let q133 := Cash.Proof.node q44 q123
   let q134 := Cash.Proof.node q130 q131
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q6 q44 q123) q132 (@Cash.Proof.aj (Scale.R g) q6 q133 q134)
   have q136 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q133 q134) q86
   have q137 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q111 q122) (Cash.Proof.left0 _ _ _ _ _ q135 q136)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q43) rfl
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q92) rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q8) rfl
   let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q143 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q92) q142
   let q144 := Cash.Proof.leaf ⟨1, 0, 1⟩ q43
   let q145 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q92) q142
   have q146 := Cash.Proof.mulL _ _ _ _ _ _ q139 (Cash.Proof.mulL _ _ _ _ _ _ q140 q141 q143) (@Cash.Proof.aj (Scale.R g) q6 q144 q145)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q63) rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q73) rfl
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q10) rfl
   have q150 := Cash.Proof.mulL _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj _ _ _ _)
   let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q73) q151
   have q153 := @Cash.Proof.aj (Scale.R g) q6 q152 (Cash.Proof.leaf ⟨1, 0, 1⟩ q63)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q41) rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q31) rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q32) rfl
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q103) rfl
   let q158 := Cash.Proof.leaf ⟨0, 1, 1⟩ q103
   have q159 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q32) q158
   let q160 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q32) q158
   have q161 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 1⟩ q31) q160
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q155 (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q159) q161
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q14) (@Eq.refl Bool true)
   let q164 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q31) q160
   let q165 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q166 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj (Scale.R g) q6 q164 q165)
   have q167 := Cash.Proof.mulL _ _ _ _ _ _ q154 q166 (@Cash.Proof.aj _ _ _ _)
   have q168 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q150 q147 q153) q167 (@Cash.Proof.aj _ _ _ _)
   have q169 := Cash.Proof.mulL _ _ _ _ _ _ q146 q168 (@Cash.Proof.aj _ _ _ _)
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q6 q20) (@Eq.refl Bool true)
   let q171 := Cash.Proof.node q152 (Cash.Proof.leaf ⟨1, 0, 1⟩ q63)
   let q172 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q41) (Cash.Proof.node q164 q165)
   let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q174 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node (Cash.Proof.node q144 q145) (Cash.Proof.node q171 q172)) q173
   have q176 := @Cash.Proof.cLeaf (Scale.R g) q6 q41 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q177 := @Cash.Proof.cLeaf (Scale.R g) q6 q31 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q178 := @Cash.Proof.cLeaf (Scale.R g) q6 q32 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q179 := Cash.Proof.right0 _ _ _ _ _ q178 (@Cash.Proof.azl (Scale.R g) q6 q158)
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q177 q179 (@Cash.Proof.azl (Scale.R g) q6 q158)
   let q181 := Cash.Proof.node q158 q165
   have q182 := @Cash.Proof.right0 (Scale.R g) _ q164 q165 q56 q158 q181 q180 (@Cash.Proof.aj (Scale.R g) q6 q158 q165)
   have q183 := Cash.Proof.both _ _ _ _ _ _ _ q176 q182 (@Cash.Proof.azl (Scale.R g) q6 q181)
   let q184 := Cash.Proof.node q171 q181
   have q185 := @Cash.Proof.right1 (Scale.R g) _ q171 q172 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q41) q56) q181 q184 q183 (@Cash.Proof.aj (Scale.R g) q6 q171 q181)
   have q186 := @Cash.Proof.cLeaf (Scale.R g) q6 q43 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q187 := @Cash.Proof.right0 (Scale.R g) _ q144 q145 (Cash.Proof.leaf ⟨0, 1, 1⟩ q43) Cash.Proof.z q145 q186 (@Cash.Proof.azl (Scale.R g) q6 q145)
   have q188 := Cash.Proof.both _ _ _ _ _ _ _ q187 q185 (@Cash.Proof.aj (Scale.R g) q6 q145 q184)
   have q189 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q145 q184) q173
   have q191 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q89 q91) (Cash.Proof.powDouble _ _ _ _ q100 q102) (@Cash.Proof.aj (Scale.R g) q6 q93 q104)
   have q192 := Cash.Proof.normAdd _ _ _ _ _ q62 q72 (@Cash.Proof.ajs (Scale.R g) q6 q64 q74)
   have q193 := @Cash.Proof.cLeaf (Scale.R g) q6 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q195 := Cash.Proof.both _ _ _ _ _ _ _ q193 q194 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   let q196 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q73) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
   have q197 := @Cash.Proof.aj (Scale.R g) q6 q93 (Cash.Proof.node q196 q104)
   have q198 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q6 q104 q196) q197
   have q199 := Cash.Proof.normSub _ _ _ _ _ q191 (Cash.Proof.normNeg _ _ _ q192 q195) q198
   have q200 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q199 (aux Z W)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q92) rfl
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q103) rfl
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q73) rfl
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R g) q6 q63) rfl
   have q205 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.aj _ _ _ _)
   let q206 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q73) (Cash.Proof.leaf ⟨0, 1, 1⟩ q63)
   let q207 := Cash.Proof.leaf ⟨1, 0, 1⟩ q103
   have q208 := Cash.Proof.mulL _ _ _ _ _ _ q205 q202 (@Cash.Proof.aj (Scale.R g) q6 q206 q207)
   have q209 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q92) (Cash.Proof.node q206 q207)
   have q210 := Cash.Proof.heqMul _ _ _ q200 (Cash.Proof.mulL _ _ _ _ _ _ q201 q208 q209)
   have q211 := @Cash.Proof.cLeaf (Scale.R g) q6 q92 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q212 := Cash.Proof.left0 _ _ _ _ _ q211 (@Cash.Proof.azl (Scale.R g) q6 q142)
   have q213 := @Cash.Proof.cLeaf (Scale.R g) q6 q103 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q214 := @Cash.Proof.left0 (Scale.R g) _ q158 q165 q207 Cash.Proof.z q165 q213 (@Cash.Proof.azl (Scale.R g) q6 q165)
   have q215 := @Cash.Proof.cLeaf (Scale.R g) q6 q63 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q216 := @Cash.Proof.cLeaf (Scale.R g) q6 q73 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q217 := Cash.Proof.left0 _ _ _ _ _ q216 (@Cash.Proof.azl (Scale.R g) q6 q151)
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q217 q215 (@Cash.Proof.azr (Scale.R g) q6 q151)
   have q219 := Cash.Proof.both _ _ _ _ _ _ _ q218 q214 (@Cash.Proof.aj (Scale.R g) q6 q151 q165)
   have q220 := Cash.Proof.both _ _ _ _ _ _ _ q212 q219 (@Cash.Proof.aj _ _ q142 _)
   let q221 := Cash.Proof.node q151 q165
   have q222 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q142 q221) q173
   have q224 := @Cash.Proof.cLeaf (Scale.R g) q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.cLeaf (Scale.R g) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := @Cash.Proof.cLeaf (Scale.R g) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q227 := @Cash.Proof.both (Scale.R g) _ q16 q15 q151 q165 Cash.Proof.z Cash.Proof.z Cash.Proof.z q225 q226 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q228 := @Cash.Proof.both (Scale.R g) _ q17 q18 q142 q221 Cash.Proof.z Cash.Proof.z Cash.Proof.z q224 q227 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q229 := @Cash.Proof.cLeaf (Scale.R g) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q230 := @Cash.Proof.both (Scale.R g) _ (Cash.Proof.node q17 q18) q21 (Cash.Proof.node q142 q221) q173 Cash.Proof.z Cash.Proof.z Cash.Proof.z q228 q229 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
   have q232 := fun (q1 : ¬norm (X ⊓ Y) ^ 2 + norm (Z ⊓ W) ^ 2 - 2 * q3 + (norm (X ⊔ Y) ^ 2 + norm (Z ⊔ W) ^ 2 - 2 * q4) ≤ norm X ^ 2 + norm Z ^ 2 - 2 * pair X Z + (norm Y ^ 2 + norm W ^ 2 - 2 * pair Y W)) =>
     have q138 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q137 (@Cash.Proof.negLE _ _ _ _ q1) :); have q175 := (Cash.Proof.hmul _ _ _ _ _ q138 (@Cash.Proof.hpos (Scale.R g) q6 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q169 q170 q174) :); have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q50 q59) q175 (Cash.Proof.right0 _ _ _ _ _ q188 q189) :);
     have q223 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q190 q210 (Cash.Proof.left0 _ _ _ _ _ q220 q222) :); have q231 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q223 q230 :); (Cash.Proof.hfalse q231 :)
   exact Classical.byContradiction q232)

theorem d_sup : (X ⊔ Z).d (Y ⊔ Z) ≤ X.d Y := by
  have h := d_sort X Z Y Z
  rw [d_self] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (X ⊔ Z) (Y ⊔ Z)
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
   have q26 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero (Scale.R g) q4)
   have q27 := Cash.Proof.powDouble _ _ _ _ q26 (@Cash.Proof.mzl (Scale.R g) q4 Cash.Proof.z)
   have q28 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps))
   have q29 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q23 q25) q27 q28
   let q30 := d (X ⊓ Z) (Y ⊓ Z)
   have q31 := Cash.Proof.preB q30 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q33 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q32
   have q34 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom (Scale.R g) q4 q2)) q15
   have q35 := @Cash.Proof.aj (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q30 2 Cash.Proof.eps)) q19
   have q36 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q30 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q39 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q33 q34 q35) q38
   have q40 := Cash.Proof.normSub _ _ _ _ _ q29 q39 (@Cash.Proof.ajs _ _ _ _)
   have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 h
   have q42 := Cash.Proof.hadd _ _ _ _ _ q41 (@Cash.Proof.hsq _ _ _ _ q32) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q43 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q16)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q46 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps))
   have q50 := fun (q1 : ¬q2 ≤ d X Y) => have q8 := (@Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q13 := (Cash.Proof.hadd _ _ _ _ _ q8 q12 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q22 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q8 (Cash.Proof.mulR _ _ _ _ _ _ q15 q18 q21) :); have q47 := (Cash.Proof.hmul _ _ _ _ _ q12 q8
     (Cash.Proof.mulR _ _ _ _ _ _ q44 q45 q46) :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q42 q47 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
     (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q49 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q22 q48 (@Cash.Proof.both _ _ q19 _ _ _ _ _ _ q37 (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl
     (Scale.R g) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q49 :)
   exact Classical.byContradiction q50)

theorem d_inf : (X ⊓ Z).d (Y ⊓ Z) ≤ X.d Y := by
  have h := d_sort X Z Y Z
  rw [d_self] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := d (X ⊓ Z) (Y ⊓ Z)
   have q3 := @Scale.instIsStrictOrderedRingR g
   let q4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   let q5 := d (X ⊔ Z) (Y ⊔ Z)
   have q6 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y))
   have q9 := Cash.Proof.preB (d X Y) _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normZero (Scale.R g) q4)
   have q12 := Cash.Proof.powDouble _ _ _ _ q11 (@Cash.Proof.mzl (Scale.R g) q4 Cash.Proof.z)
   have q13 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps))
   have q14 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) q12 q13
   have q15 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R g) q4 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q16
   have q18 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q5 _ (@Cash.Proof.normAtom _ _ q5)) q7
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 2 Cash.Proof.eps)
   have q20 := @Cash.Proof.ajs (Scale.R g) q4 q19 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2 Cash.Proof.eps))
   have q21 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q5 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre q2 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q17 q18 q20) q23
   have q25 := Cash.Proof.normSub _ _ _ _ _ q14 q24 (@Cash.Proof.ajs _ _ _ _)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 h
   have q27 := @Cash.Proof.cLeaf (Scale.R g) q4 (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q27
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 q2) q28 (@Cash.Proof.aj _ _ _ _)
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q4) (@Cash.Proof.azl (Scale.R g) q4 Cash.Proof.z)
   have q32 := @Cash.Proof.azr (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d X Y) 1 Cash.Proof.eps))
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q4 (d X Y)) q31 q32
   have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (@d_nonneg g A V X Y)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   let q36 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q37 := Cash.Proof.preR (d X Y) _ _ _ 1 (@Cash.Proof.epsR (Scale.R g) q4 q36)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q39 := Cash.Proof.pre (d X Y) 1 q36
   have q40 := @Cash.Proof.ajs (Scale.R g) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d X Y) 2 Cash.Proof.eps))
   have q43 := Cash.Proof.preL (d X Y) _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q4 q36)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
   have q45 := @Cash.Proof.aj (Scale.R g) q4 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q49 := fun (q1 : ¬q2 ≤ d X Y) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q41 := (Cash.Proof.hmul _ _ _ _ _ q30 q34 (Cash.Proof.mulL _ _ _ _ _ _ q38 q35 q40) :);
     have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q26 q41 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
     have q46 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.hadd _ _ _ _ _ _ _ q30 q34 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)))
     (Cash.Proof.mulL _ _ _ _ _ _ q16 q44 q45) :); have q47 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q42 q46 (@Cash.Proof.both _ _ _ _ q19 _ _ _ _ (@Cash.Proof.left1 _ _ _ _ q19 _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
     (@Cash.Proof.azr _ _ _)) (@Cash.Proof.cLeaf _ _ q39 _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q7) q47 q21 :); (Cash.Proof.hfalse q48 :)
   exact Classical.byContradiction q49)

theorem d_clip (a : g.R) : (X.clip a).d (Y.clip a) ≤ X.d Y :=
  (d_inf ..).trans (d_sup ..)

end Pt
end OAI.NumberTheory.RankCircuits.Arena
