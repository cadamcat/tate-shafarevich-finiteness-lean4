-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Portal
public import OAI.NumberTheory.RankCircuits.HX.Bar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Portal

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}
variable [H.Rolls] {B : G.R}

/-- Middle-lattice quotient portal. -/
structure Valid (P : Portal X X') (B : G.R) : Prop where
  injective : P.i.Injective
  suffix_le : X.rollIm B ≤ P.lattice
  surjective : P.j.Surjective
  ker : P.j.ker = P.src.rollIm B

namespace Valid

variable {P : Portal X X'} (h : P.Valid B)
include h

theorem image_ker : P.i.image P.j.ker = P.lattice.roll B := by
  rw [h.ker, Hom.image_rollIm]

theorem dim_roll_send (U : X.Sub) (t : G.R) :
    ((P.send U).roll t).dim = ((P.cross U).roll t).leak (P.lattice.roll B) := by
  rw [send, ← Hom.image_roll, ← Sub.leak_bot, Hom.leak_image,
    ← P.image_preimage, ← Hom.image_roll, ← h.image_ker, Hom.leak_image,
    h.injective.preimage_image]
  rfl

variable {U : X.Sub} {t m n : G.R}

theorem ker_le (x : X.Free (2 * B) n) (ht : t ≤ B) :
    X.rollKer t ≤ P.lattice := by
  rw [x.ker]
  exact (X.rollIm_anti (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q5 := fun (q1 : ¬B ≤ 2 * B - t) => have q3 : ((2 * B - t) : (Scale.R G)) < B := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination ht + q3 : (0 : (Scale.R G)) < 0) :)
                            exact Classical.byContradiction q5) : B ≤ 2*B - t)).trans h.suffix_le

variable (x : X.Free (2 * B) n) (u : U.Free (2 * B) m)
include x u

theorem roll_cross (ht : t ≤ B) :
    (P.cross U).roll t = U ⊓ P.lattice.roll t := by
  have e := U.roll_inf_back (P.lattice.roll t) t
  rw [P.lattice.back_roll,sup_eq_right.mpr (h.ker_le x ht),
    ← u.inf_rollIm x, inf_assoc, inf_of_le_right (P.lattice.roll_le_rollIm t)] at e
  exact e

theorem dim_roll_cross (ht : t ≤ B) :
    ((P.cross U).roll t).dim = (P.cross U).dim - max t 0 * m := by
  rw [Sub.dim_roll,cross,inf_assoc,inf_of_le_right (h.ker_le x ht),
    ← Sub.depth_ker,u.depth]
  rw [min_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q4 := @Scale.instIsStrictOrderedRingR G
                       let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                       have q6 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (max t 0)) q6
                       let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps)
                       have q9 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) q8
                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 t) q7 q9
                       have q12 := fun (q3 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) q7 (@Cash.Proof.azl (Scale.R G) q5 q8)
                       have q16 := fun (q13 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q13
                       have q17 := And.right (@Cash.Rules.max_rule (Scale.R G) q5 t 0)
                       have q19 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 t) q19
                       let q21 := Cash.Proof.pre B 1 Cash.Proof.eps
                       have q22 := @Cash.Proof.ajs (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                       have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 B) q20 q22
                       have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 ht
                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q5 q21) rfl
                       have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q5 2) (@Cash.Proof.normAtom (Scale.R G) q5 B) q25
                       have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
                       have q28 := @Cash.Proof.azr (Scale.R G) q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q21)
                       have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q26 q27 q28) (Sub.Free.nonneg x)
                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q5 q21) rfl
                       have q31 := Cash.Proof.hmul _ _ _ _ _ q29 (@Cash.Proof.hpos (Scale.R G) q5 (⟨1, 0, 1⟩) rfl) q30
                       have q32 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                       have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (max t 0)) (Cash.Proof.normNeg _ _ _ q26 q32) (@Cash.Proof.aj _ _ _ _)
                       have q35 := @Cash.Proof.aLeaf (Scale.R G) q5 q21 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q36 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                       have q39 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q40 := @Cash.Proof.cLeaf (Scale.R G) q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
                       have q47 := fun (q1 : ¬max t 0 ≤ 2 * B) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q31 q34
                         (Cash.Proof.right1 _ _ _ _ _ q35 q36) :); have q43 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) q8)) =>
                         have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q18 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ q8 _ _ _ q6 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                         have q42 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q38 q41 :); (Cash.Proof.hfalse q42 :) :); have q46 := (fun (q44 : Cash.Proof.Holds Cash.Proof.Kind.eq q8) =>
                         have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 (@Cash.Proof.hadd _ _ _ _ _ q8 _ q34 q44 (@Cash.Proof.left0 _ _ _ _ q8 _ _ q6 (@Cash.Proof.azl _ _ _))) q32 :); (Cash.Proof.hfalse q45 :) :);
                         (Or.elim (Or.imp q12 q16 (And.right q17)) q43 q46 :)
                       exact Classical.byContradiction q47))]

/-- Free subspaces give free slices. -/
theorem free_send : (P.send U).Free B m := by
  have nB : 0 ≤ B := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q6 := fun (q1 : ¬0 ≤ B) => have q3 : (0 : (Scale.R G)) ≤ (2 * B) := ((Sub.Free.nonneg x) :); have q4 : (B : (Scale.R G)) < 0 := ((not_le.mp q1) :);
                           (lt_irrefl _ (by linear_combination q3 + 2 * q4 : (0 : (Scale.R G)) < 0) :)
                         exact Classical.byContradiction q6)
  refine ⟨nB, fun t => ?_⟩
  rw [h.dim_roll_send,Sub.leak]
  rcases le_total t B with ht|ht
  · have e : (P.cross U).roll t ⊓ P.lattice.roll B = (P.cross U).roll B := by
      rw [h.roll_cross x u ht,h.roll_cross x u le_rfl,
        inf_assoc,inf_of_le_right (P.lattice.roll_anti ht)]
    rw [e,h.dim_roll_cross x u ht,h.dim_roll_cross x u le_rfl]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := max t 0
     let q3 := Sub.dim (cross P U) - q2 * m - (Sub.dim (cross P U) - max B 0 * m)
     let q4 := B - q2
     let q5 := max q4 0 * m
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
     let q9 := Cash.Proof.pre (max q4 0) 1 Cash.Proof.eps
     have q10 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q8 q9)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 (@Eq.refl Bool true)
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max q4 0)) (@Cash.Proof.normAtom (Scale.R G) q8 m) q11
     have q13 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.dim (cross P U))
     let q14 := Cash.Proof.pre m 1 Cash.Proof.eps
     have q15 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normAtom (Scale.R G) q8 m) q16
     have q18 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q2 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs _ _ _ _)
     let q20 := Cash.Proof.pre (max B 0) 1 Cash.Proof.eps
     have q21 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q8 q20)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max B 0)) (@Cash.Proof.normAtom (Scale.R G) q8 m) q22
     have q24 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 q20) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q23 q24) (@Cash.Proof.ajs _ _ _ _)
     have q26 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre (Sub.dim (cross P U)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 q20) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := Cash.Proof.both _ _ _ _ _ _ _ q27 q26 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q29 := Cash.Proof.normSub _ _ _ _ _ q19 (Cash.Proof.normNeg _ _ _ q25 q28) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q26 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
     have q30 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre q2 1 q14) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q30 q24 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q32 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q29 q31) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q33 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => Cash.Proof.certify _ _ _ _ q32 q6
     let q35 := Cash.Proof.pre m 1 q9
     have q36 := @Cash.Proof.cLeaf (Scale.R G) q8 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
     have q38 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35))
     have q39 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q12 q36) (Cash.Proof.left1 _ _ _ _ _ q37 q38)
     have q40 := fun (q34 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q39 q34
     have q42 := @Cash.Proof.cLeaf (Scale.R G) q8 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     have q46 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 B 0)
     have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max B 0)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q46)
     have q48 := @Cash.Proof.cLeaf (Scale.R G) q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 t 0)
     have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q50)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
     have q53 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q4 0)
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max q4 0)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q53)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q62 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q63 := @Cash.Proof.cLeaf (Scale.R G) q8 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) q63
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
     have q66 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q65
     have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q64 q66
     have q68 := @Cash.Proof.cLeaf (Scale.R G) q8 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max q4 0)) (Cash.Proof.normNeg _ _ _ q67 q70) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q72 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 q4 0)
     have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 q72
     have q74 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q74) rfl
     have q76 := Cash.Proof.mulL _ _ _ _ _ _ q75 q55 (@Cash.Proof.ajs _ _ _ _)
     have q77 := Cash.Proof.mulL _ _ _ _ _ _ q52 q76 (@Cash.Proof.aj _ _ _ _)
     have q80 := fun (q78 : max B 0 = B) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ B _ _ q45 _ (@Cash.Proof.normAtom (Scale.R G) q8 B) (@Cash.Proof.normNeg _ _ _ q61 q45 (@Cash.Proof.normAtom (Scale.R G) q8
       (max B 0)) q48) (@Cash.Proof.aj _ _ _ q45)) q78
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max B 0)) q48
     have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q82 (@Cash.Proof.azl (Scale.R G) q8 q45)
     have q85 := fun (q81 : max B 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q83 q81
     have q87 := @Cash.Proof.cLeaf (Scale.R G) q8 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q74) rfl
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
     have q93 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q20))
     have q95 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     have q97 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 q20)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
     have q99 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)))
     have q101 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
     have q102 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)))
     have q103 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q27 q101) q102
     have q104 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
     let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q35) rfl
     have q116 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre q2 1 q14)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
     have q120 := @Cash.Proof.cLeaf (Scale.R G) q8 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q125 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 B 0)
     have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ B q61 _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max B 0)) (@Cash.Proof.normNeg _ _ B _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q69)
       (@Cash.Proof.ajs _ _ q61 _)) q125
     have q127 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q127) rfl
     have q129 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q20)
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
     have q131 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20))
     have q135 := fun (q133 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ q112 _ q67 (@Cash.Proof.normNeg _ _ _ q124 q112 (@Cash.Proof.normAtom (Scale.R G) q8 (max q4 0))
       (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) (@Cash.Proof.left1 _ _ q65 _ q112 _ _ (@Cash.Proof.aj _ _ _ q112) (@Cash.Proof.aj _ _ q65 _))) q133
     have q138 := fun (q136 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q112 q112 (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.normNeg _ _ _ q124 q112 (@Cash.Proof.normAtom
       (Scale.R G) q8 (max q4 0)) (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) (@Cash.Proof.azl _ _ q112)) q136
     have q140 := @Cash.Proof.cLeaf (Scale.R G) q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q62) rfl
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
     have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q9) rfl
     have q147 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q124
     let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
     have q149 := @Cash.Proof.aj (Scale.R G) q8 q148 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) q124)
     have q150 := Cash.Proof.mulL _ _ _ _ _ _ q144 (Cash.Proof.mulL _ _ _ _ _ _ q145 q146 q147) q149
     have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR m _ _ _ 1 q74) rfl
     have q152 := Cash.Proof.mulL _ _ _ _ _ _ q151 q11 (@Cash.Proof.ajs _ _ _ _)
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q95 rfl
     have q155 := Cash.Proof.mulL _ _ _ _ _ _ q113 q154 (@Cash.Proof.aj _ _ _ _)
     have q156 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
     have q158 := @Cash.Proof.azr (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q20))
     have q159 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)))
     have q160 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q36 q158) q159
     have q161 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
     have q173 := fun (q171 : max t 0 = t) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ t q2 _ q65 _ (@Cash.Proof.normAtom _ _ t) q64 (@Cash.Proof.aj _ _ _ q65)) q171
     have q175 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q64 (@Cash.Proof.azl (Scale.R G) q8 q65)
     have q177 := fun (q174 : max t 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q175 q174
     have q182 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 t) q182
     have q184 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q183 q184
     have q186 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 ht
     have q195 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q195) rfl
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
     have q198 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14))
     have q201 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps)
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q201) rfl
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q127) rfl
     have q204 := Cash.Proof.mulR _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj _ _ _ _)
     have q224 := fun (q41 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q35)))) => have q108 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) => have q56 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q43 q55) q41
       (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
       have q57 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q43 q52) q56 (@Cash.Proof.right0 _ _ _ _ _ _ _ q30 (@Cash.Proof.azl _ _ _)) :); have q59 := (fun
       (q44 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => have q49 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q47 q44 q48) q22 :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q57 q24 :); (Cash.Proof.hfalse q58 :) :);
       have q107 := (fun (q60 : Cash.Proof.Holds Cash.Proof.Kind.gt q61) => have q89 := (fun (q86 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q86 q60 q87) :); have q90 := (Or.resolve_right
       (Or.imp q80 q85 (And.right q46)) q89 :); have q94 := (Cash.Proof.heqMul _ _ _ q90 (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) :); have q100 := (Cash.Proof.heqMul _ _ _ q94 (Cash.Proof.mulL _ _ _ _ _ _ q98 q96 q99) :);
       have q105 := (Cash.Proof.hadd _ _ _ _ _ q41 q100 (Cash.Proof.left1 _ _ _ _ _ q103 q104) :); have q106 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q73 q43 q77) q105
       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q30 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q35 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z))
       (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q106 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q87) q59 q107 :) :); have q222 := (fun (q109 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q14)) => have q118 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hmul _ _ _ _ q61 _ _ q47 q109 q22) q41 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q24 q101)
       (@Cash.Proof.aj _ _ _ _)) :); have q132 := (Cash.Proof.hmul _ _ _ _ _ q109 q126 (Cash.Proof.mulR _ _ _ _ _ _ q128 q130 q131) :); have q164 := (fun (q123 : Cash.Proof.Holds Cash.Proof.Kind.gt q124) => have q142 := (fun
       (q139 : Cash.Proof.Holds Cash.Proof.Kind.eq q112) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q139 q123 q140) :); have q143 := (Or.resolve_right (Or.imp q135 q138 (And.right q53)) q142 :); have q153 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heqMul _ _ _ q143 q150) (Cash.Proof.mulL _ _ _ _ _ _ q16 q152 q104) :); have q157 := (Cash.Proof.heqMul _ _ _ q153 (Cash.Proof.mulL _ _ _ _ _ _ q117 q155 q156) :); have q162 := (Cash.Proof.hadd _ _ _ _ _ q41 q157
       (Cash.Proof.both _ _ _ _ _ _ _ q18 q160 q161) :); have q163 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q132 q162 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q24 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q163 :) :); have q166 := (fun (q110 : Cash.Proof.Holds Cash.Proof.Kind.ge q65) => have q115 := (Cash.Proof.heqMul _ _ _
       (@Cash.Proof.heq _ _ _ q65 q51 q110 q63) q16 :); have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q115 q117) q118 (Cash.Proof.right0 _ _ _ _ _ q30 q101) :); have q122 := (fun
       (q111 : Cash.Proof.Holds Cash.Proof.Kind.ge q112) => have q114 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heq _ _ _ q112 q54 q111 (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) q11) q113 :);
       have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q114 q119 q120 :); (Cash.Proof.hfalse q121 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q140) q122 q164 :) :); have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q41
       (Cash.Proof.hmul _ _ _ _ _ q109 q186 q204) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q220 := (fun (q167 : Cash.Proof.Holds Cash.Proof.Kind.gt q148) =>
       have q180 := (fun (q178 : Cash.Proof.Holds Cash.Proof.Kind.eq q65) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q178 q167 q68) :); have q181 := (Or.resolve_right (Or.imp q173 q177 (And.right q50)) q180 :);
       have q187 := (Cash.Proof.hadd _ _ _ _ _ q167 q186 (@Cash.Proof.right0 _ _ _ _ q148 _ _ (@Cash.Proof.ajs _ _ q148 _) (@Cash.Proof.aj _ _ _ _)) :); have q188 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q126 q187
       (@Cash.Proof.right1 _ _ _ _ _ q61 _ (@Cash.Proof.left0 _ _ _ q61 _ _ q61 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q61)) (@Cash.Proof.aj _ _ _ q61)) :);
       have q189 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q181 q188 (@Cash.Proof.right0 _ _ _ q61 _ _ q61 (@Cash.Proof.both _ _ _ q65 _ q148 _ _ _ q182 q68 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl _ _ q61)) :);
       have q191 := (fun (q170 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) => have q190 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q170 q189 q87 :); (Cash.Proof.hfalse q190 :) :); have q192 := (Or.resolve_right (Or.imp q80 q85
       (And.right q46)) q191 :); have q193 := (Cash.Proof.heqMul _ _ _ q192 (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) :); have q194 := (Cash.Proof.heqMul _ _ _ q193 (Cash.Proof.mulL _ _ _ _ _ _ q98 q96 q99) :);
       have q199 := (Cash.Proof.heqMul _ _ _ q181 (Cash.Proof.mulL _ _ _ _ _ _ q196 q197 q198) :); have q200 := (Cash.Proof.hadd _ _ _ _ _ q194 q199 (@Cash.Proof.ajs _ _ _ _) :);
       have q206 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q200 q205 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q30 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ q24 q101) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) q101) :); have q208 := (fun
       (q168 : Cash.Proof.Holds Cash.Proof.Kind.ge q112) => have q169 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heqMul _ _ q124 _ _ (@Cash.Proof.heq _ _ q124 q112 q54 q168 (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) q11) q113 :);
       have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q169 q206 q120 :); (Cash.Proof.hfalse q207 :) :); have q216 := (Cash.Proof.hadd _ _ _ _ _ q194 q41 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _
       (@Cash.Proof.right0 _ _ _ _ _ _ _ q24 q101) q102) q104) :); have q218 := (fun (q209 : Cash.Proof.Holds Cash.Proof.Kind.gt q124) => have q212 := (fun (q210 : Cash.Proof.Holds Cash.Proof.Kind.eq q112) => Cash.Proof.hfalse
       (Cash.Proof.hadd _ _ _ _ _ q210 q209 q140) :); have q213 := (Or.resolve_right (Or.imp q135 q138 (And.right q53)) q212 :); have q214 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q213 q150)
       (Cash.Proof.mulL _ _ _ _ _ _ q16 q152 q104) :); have q215 := (Cash.Proof.heqMul _ _ _ q214 (Cash.Proof.mulL _ _ _ _ _ _ q117 q155 q156) :); have q217 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q215 q216
       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q30 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q120 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q217 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q140) q208 q218 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ q65 _ q68) q166 q220 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q42) q108 q222 :)
     have q226 := @Cash.Proof.cLeaf (Scale.R G) q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 rfl
     have q241 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ q24 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) q156
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
     have q250 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
     have q251 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
     have q252 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q27 q250) q251
     have q263 := @Cash.Proof.epsR (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q263 rfl
     have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q116 rfl
     have q266 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q201) rfl
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL m _ _ _ 1 q127) rfl
     have q271 := Cash.Proof.mulR _ _ _ _ _ _ q269 q270 (@Cash.Proof.aj _ _ _ _)
     have q272 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q273 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)))
     have q274 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
     have q276 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q277 := Cash.Proof.both _ _ _ _ _ _ _ q18 q276 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q278 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q36 (@Cash.Proof.azr _ _ _)) q99
     have q279 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m _ _ _ 1 q127) rfl
     have q282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q129 rfl
     have q284 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q285 := Cash.Proof.both _ _ _ _ _ _ _ q27 q284 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q296 := Cash.Proof.both _ _ _ _ _ _ _ q30 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ q120 (@Cash.Proof.azr _ _ _)) q99) q279
     have q302 := fun (q225 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q14)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre m 1 q20)) (Cash.Proof.leaf
       ⟨0, 1, 0⟩ q35)))) => have q245 := (fun (q227 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) => have q229 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (@Cash.Proof.hmul _ _ _ _ q124 _ _ q54 q227 q11) q225
       (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q36 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q230 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
       (@Cash.Proof.hmul _ _ _ _ q148 _ _ q51 q227 q16) q229 (@Cash.Proof.right0 _ _ _ _ _ _ _ q18 (@Cash.Proof.azl _ _ _)) :); have q234 := (fun (q228 : Cash.Proof.Holds Cash.Proof.Kind.ge q45) => have q231 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heq _ _ q47 q228 q48) q22 :); have q233 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q231 q232) q230 q27 :); (Cash.Proof.hfalse q233 :) :); have q243 := (fun
       (q235 : Cash.Proof.Holds Cash.Proof.Kind.gt q61) => have q238 := (fun (q236 : Cash.Proof.Holds Cash.Proof.Kind.eq q45) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q236 q235 q87) :); have q239 := (Or.resolve_right (Or.imp q80 q85
       (And.right q46)) q238 :); have q240 := (Cash.Proof.heqMul _ _ _ q239 (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) :); have q242 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hmul _ _ _ _ _ _ _ q73 q227
       (Cash.Proof.mulL _ _ _ _ _ _ q16 q152 q104)) (Cash.Proof.hadd _ _ _ _ _ q225 q240 q241) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q36 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q242 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q87) q234 q243 :) :); have q300 := (fun
       (q246 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) => have q253 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q246 q249) q225 q252 :);
       have q275 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q225 (Cash.Proof.hmul _ _ _ _ _ q246 q186 q271) (Cash.Proof.both _ _ _ _ _ _ _ q272 q273 q274) :); have q283 := (Cash.Proof.hmul _ _ _ _ _ q246 q126
       (Cash.Proof.mulR _ _ _ _ _ _ q281 q282 q93) :); have q289 := (fun (q247 : Cash.Proof.Holds Cash.Proof.Kind.ge q112) => have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q124 _ _
       (@Cash.Proof.heq _ _ q124 q112 q54 q247 (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) q11) q253 (@Cash.Proof.right1 _ _ _ _ _ _ _ q36 (@Cash.Proof.azr _ _ _)) :); have q256 := (fun
       (q248 : Cash.Proof.Holds Cash.Proof.Kind.ge q65) => have q255 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.heqMul _ _ q148 _ _ (@Cash.Proof.heq _ _ q148 q65 q51 q248 q63) q16) q254 q18 :);
       (Cash.Proof.hfalse q255 :) :); have q287 := (fun (q257 : Cash.Proof.Holds Cash.Proof.Kind.gt q148) => have q260 := (fun (q258 : Cash.Proof.Holds Cash.Proof.Kind.eq q65) => Cash.Proof.hfalse
       (Cash.Proof.hadd _ _ _ _ _ q258 q257 q68) :); have q261 := (Or.resolve_right (Or.imp q173 q177 (And.right q50)) q260 :); have q262 := (Cash.Proof.heqMul _ _ _ q261 (Cash.Proof.mulL _ _ _ _ _ _ q196 q197 q198) :);
       have q267 := (Cash.Proof.heqMul _ _ _ q262 (Cash.Proof.mulL _ _ _ _ _ _ q265 q264 q266) :); have q268 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.heqMul _ _ q124 _ _ (@Cash.Proof.heq _ _ q124 q112 q54 q247
       (@Cash.Proof.cLeaf _ _ q9 _ _ (@Eq.refl Bool true))) q11) q267 (@Cash.Proof.ajs _ _ _ _) :); have q280 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q268 q275 (Cash.Proof.both _ _ _ _ _ _ _ q277 q278 q279) :);
       have q286 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q283 q280 q285 :); (Cash.Proof.hfalse q286 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q68) q256 q287 :) :); have q298 := (fun
       (q290 : Cash.Proof.Holds Cash.Proof.Kind.gt q124) => have q293 := (fun (q291 : Cash.Proof.Holds Cash.Proof.Kind.eq q112) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q291 q290 q140) :); have q294 := (Or.resolve_right
       (Or.imp q135 q138 (And.right q53)) q293 :); have q295 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q294 q150) (Cash.Proof.mulL _ _ _ _ _ _ q16 q152 q104) :);
       have q297 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q283 (Cash.Proof.hadd _ _ _ _ _ q225 q295 q296) q285 :); (Cash.Proof.hfalse q297 :) :); (Or.elim (Cash.Proof.branchWeak _ _ q140) q289 q298 :) :);
       (Or.elim (Cash.Proof.branchWeak _ _ q226) q245 q300 :)
     have q304 := fun (q1 : ¬q3 = q5) => Or.elim (Or.imp q33 q40 (Cash.Proof.neCases _ _ _ q1)) q224 q302
     exact Classical.byContradiction q304)
  · rw [inf_of_le_left
      ((Sub.roll_mono t (show P.cross U ≤ P.lattice from inf_le_right)).trans
        (P.lattice.roll_anti ht))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Sub.dim (Sub.roll (cross P U) t) - Sub.dim (Sub.roll (cross P U) t)
     let q3 := B - max t 0
     let q4 := max q3 0
     let q5 := q4 * m
     have q7 := @Scale.instIsStrictOrderedRingR G
     let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
     have q9 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q9) rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) (@Cash.Proof.normAtom (Scale.R G) q8 m) q10
     have q12 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.dim (Sub.roll (cross P U) t))
     have q13 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre (Sub.dim (Sub.roll (cross P U) t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q12 q13) q13
     have q15 := Cash.Proof.normNeg _ _ _ q14 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
     have q16 := Cash.Proof.normSub _ _ _ _ _ q11 q15 (@Cash.Proof.azr _ _ _)
     have q17 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q5) => Cash.Proof.certify _ _ _ _ q16 q6
     let q19 := Cash.Proof.pre q4 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q20 := @Cash.Proof.cLeaf (Scale.R G) q8 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
     have q22 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q11 q20) q21
     have q23 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q2) => Cash.Proof.certify _ _ _ _ q22 q18
     let q26 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q28 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q3 0)
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left q28)
     have q30 := @Cash.Proof.cLeaf (Scale.R G) q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q19) rfl
     have q33 := @Cash.Proof.cLeaf (Scale.R G) q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max t 0)) q38
     have q40 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps))
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q39 q40
     have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) q30
     have q43 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps)) q27
     have q44 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max t 0) 1 Cash.Proof.eps)) q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
     have q45 := Cash.Proof.normSub _ _ _ _ _ q41 q42 (Cash.Proof.left0 _ _ _ _ _ q43 q44)
     have q47 := fun (q37 : max q3 0 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q37
     have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q42 (@Cash.Proof.azl (Scale.R G) q8 q27)
     have q51 := fun (q48 : max q3 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 q48
     have q56 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 B) q56
     have q58 := @Cash.Proof.ajs (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
     have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 t) q57 q58
     have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 ht
     have q62 := And.left (@Cash.Rules.max_rule (Scale.R G) q8 t 0)
     have q63 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 t) q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (max t 0)) q64 (@Cash.Proof.aj _ _ _ _)
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 q62
     have q69 := fun (q36 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)) => have q54 := (fun (q52 : Cash.Proof.Holds Cash.Proof.Kind.eq q27) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q27 _ _ q52 q36
       (@Cash.Proof.cLeaf _ _ q26 _ _ rfl)) :); have q55 := (Or.resolve_right (Or.imp q47 q51 (And.right q28)) q54 :); have q61 := (Cash.Proof.hadd _ _ _ _ _ q60 q36 (@Cash.Proof.ajs _ _ _ _) :);
       have q67 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q61 q66 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.left1 _ _ _ _ _ _ _ q63 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
       have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q67 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ q27 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ q26 _ _ rfl) (@Cash.Proof.azl
       (Scale.R G) q8 Cash.Proof.z)) q56 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q68 :)
     have q71 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)) => have q35 := (fun (q25 : Cash.Proof.Holds Cash.Proof.Kind.ge q27) => have q31 := (Cash.Proof.heqMul _ _ _
       (Cash.Proof.heq _ _ q29 q25 q30) q10 :); have q34 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q31 q32) q24 q33 :); (Cash.Proof.hfalse q34 :) :);
       (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q35 q69 :)
     have q77 := fun (q72 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) => have q75 := (fun (q73 : Cash.Proof.Holds Cash.Proof.Kind.ge q27) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ _ _ _
       (@Cash.Proof.heqMul _ _ _ _ _ (@Cash.Proof.heq _ _ _ q27 q29 q73 q30) q10) q72 q20) :); (Or.elim (@Cash.Proof.branchWeak _ _ q27 _ (@Cash.Proof.cLeaf _ _ q26 _ _ rfl)) q75 q69 :)
     have q79 := fun (q1 : ¬q2 = q5) => Or.elim (Or.imp q17 q23 (Cash.Proof.neCases _ _ _ q1)) q71 q77
     exact Classical.byContradiction q79)

end Valid

/-- Exact index change for nested lattices. -/
theorem Maps.leak_range {P : Portal X X'} {Q : Portal X Y'} {g}
    (hg : Q.Maps P (Hom.id X) g)
    (hp : P.Valid B) (hq : Q.Valid B)
    (U : X.Sub) :
    (P.send U).leak g.range = (P.cross U).dim - (Q.cross U).dim := by
  have ident (V : X.Sub) : (Hom.id X).image V = V := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
  have hqp : Q.lattice ≤ P.lattice := by
    simpa [ident] using hg.lattice
  have er : g.range = P.send Q.lattice := by
    have e := hg.send_image hp.injective (Q.cross ⊤) inf_le_right
    rw [Q.send_cross,Q.send_top hq.surjective] at e
    simpa [cross,ident] using e.symm
  have hker : P.i.image P.j.ker ≤ Q.lattice := by
    rw [hp.image_ker]
    exact (P.lattice.roll_le_rollIm B).trans hq.suffix_le
  rw [er,P.leak_send_eq U _ hker,Sub.leak,cross,inf_assoc,
    inf_of_le_right hqp]
  rfl
end Portal
end OAI.NumberTheory.RankCircuits.Square
