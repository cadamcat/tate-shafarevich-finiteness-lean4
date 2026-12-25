-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

private theorem exists_min {a b : G.R} (ab : a ≤ b)
    {f : G.R → G.R} (h : Legal f) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  simpa using Legal.max_interval (f := fun x => -f x) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (h J) ‹Plot x›)) ab

namespace Obj.Sub

variable {s t : G.R}

theorem depth_mono (e : U ≤ V) (t : G.R) : U.depth t ≤ V.depth t := by
  rw [depth_ker,depth_ker]
  exact dim_mono (inf_le_inf_right _ e)

theorem depth_mono_time (U : X.Sub) (e : s ≤ t) : U.depth s ≤ U.depth t :=
  sub_le_sub le_rfl (dim_mono (U.roll_anti e))

theorem depth_nonneg (U : X.Sub) (t : G.R) : 0 ≤ U.depth t := by rw [depth_ker]; exact dim_nonneg _

theorem depth_le (U : X.Sub) (t : G.R) : U.depth t ≤ U.dim :=
  sub_le_self _ (dim_nonneg _)

theorem depth_zero (U : X.Sub) : U.depth 0 = 0 := by simp [depth]

theorem depth_roll (U : X.Sub) (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
    (U.roll s).depth t = U.depth (s+t) - U.depth s := by
  simp [depth,roll_roll _ s0 t0]

private theorem half (U : X.Sub) {a x b : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (e : a+b = 2*x) :
    U.depth a + U.depth b ≤ 2 * U.depth x := by
  have h := depth_mono (U.roll_anti ax) (x-a)
  rw [depth_roll _ (a0.trans ax) (sub_nonneg.mpr ax),
    depth_roll _ a0 (sub_nonneg.mpr ax),
    show x+(x-a) = b by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Scale.instIsStrictOrderedRingR G
                         let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                         let q4 := Cash.Proof.pre x 1 Cash.Proof.eps
                         have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q3 q4) rfl
                         have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q3 2) (@Cash.Proof.normAtom (Scale.R G) q3 x) q5
                         let q7 := Cash.Proof.pre b 1 Cash.Proof.eps
                         have q8 := @Cash.Proof.cLeaf (Scale.R G) q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q9 := Cash.Proof.pre a 1 Cash.Proof.eps
                         have q10 := @Cash.Proof.cLeaf (Scale.R G) q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q11 := Cash.Proof.both _ _ _ _ _ _ _ q8 q10 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                         have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.ajs _ _ _ _)) q11
                         let q13 := Cash.Proof.leaf ⟨2, 0, 0⟩ q4
                         let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                         let q15 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14
                         have q16 := Cash.Proof.normSub _ _ _ _ _ q6 q12 (@Cash.Proof.ajs (Scale.R G) q3 q13 q15)
                         have q17 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 e
                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q4) rfl
                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q7) rfl
                         have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q9) rfl
                         have q21 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                         let q22 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                         have q23 := @Cash.Proof.aj (Scale.R G) q3 q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4)
                         have q24 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q19 q20 q21) q18 q23
                         have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 a) q10
                         have q27 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) q14
                         have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 x) q26 q27
                         have q29 := @Cash.Proof.aLeaf (Scale.R G) q3 q4 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q30 := Cash.Proof.right1 _ _ _ _ _ q29 (@Cash.Proof.aj (Scale.R G) q3 q14 q13)
                         have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 x) q28 q30
                         have q32 := @Cash.Proof.cLeaf (Scale.R G) q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q33 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                         have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) (Cash.Proof.normNeg _ _ _ q31 q34) (@Cash.Proof.right0 _ _ _ _ _ q22 _ q21 q23)
                         have q36 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt (x + (x - a)) b) => Cash.Proof.certify _ _ _ _ q35 q25
                         have q39 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt b (x + (x - a))) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ b _ _ _ q31 (@Cash.Proof.normNeg _ _ b _ _ (@Cash.Proof.normAtom
                           (Scale.R G) q3 b) q8) (@Cash.Proof.left0 _ _ q14 q13 _ q15 _ (@Cash.Proof.ajs _ _ q14 _) (@Cash.Proof.aj _ _ q15 q13))) q37
                         have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q7) rfl
                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q9) rfl
                         have q43 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14
                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q4) rfl
                         have q45 := @Cash.Proof.mulL (Scale.R G) _ q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15 q13 (Cash.Proof.node q15 q13) (Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43) q44
                           (@Cash.Proof.aj (Scale.R G) q3 q15 q13)
                         have q46 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q17 q24) q45
                         have q47 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q48 := Cash.Proof.both _ _ _ _ _ _ _ q11 q47 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                         have q50 := fun (q40 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q40 q46 q48)
                         have q53 := fun (q1 : ¬x + (x - a) = b) => have q51 := (Or.resolve_left (Or.imp q36 q39 (Cash.Proof.neCases _ _ _ q1)) q50 :); have q52 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q17 q24) q51 q48 :);
                           (Cash.Proof.hfalse q52 :)
                         exact Classical.byContradiction q53), add_sub_cancel] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U x)) q5
   have q7 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (depth U b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U b)) q6 q7
   have q9 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q12 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) q12
   have q14 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U a) 1 Cash.Proof.eps))
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U x)) q13 q14
   have q16 := @Cash.Proof.aLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q17 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U b) 1 Cash.Proof.eps))
   have q18 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (depth U a) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨2, 0, 0⟩
     (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps))
   have q19 := Cash.Proof.normSub _ _ _ _ _ q15 (@Cash.Proof.normNeg _ q4 _ _ _ q8 q11) (Cash.Proof.both _ _ _ _ _ _ _ q17 q16 q18)
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 h
   have q21 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (depth U x) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.normAtom (Scale.R G) q4 (depth U x)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL _ _ _) rfl)) q21
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) (@Cash.Proof.normAtom (Scale.R G) q4 (depth U b)) (@Cash.Proof.ajs _ _ _ _)) q22 (@Cash.Proof.aj _ _ _ _)
   have q26 := fun (q1 : ¬depth U a + depth U b ≤ 2 * depth U x) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ _ _ _ _ q20 q24
     (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) q21 (@Cash.Proof.azl
     (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q25 :)
   exact Classical.byContradiction q26)

set_option maxHeartbeats 4000000 in
theorem depth_concave (U : X.Sub) {a b x : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (xb : x ≤ b) :
    (b-x)*U.depth a + (x-a)*U.depth b ≤ (b-a)*U.depth x := by
  obtain ⟨y,ay,yb,f⟩ := exists_min (ax.trans xb)
    (show Legal (fun y => (b-a)*U.depth y - ((b-y)*U.depth a + (y-a)*U.depth b)) by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (b - a) J)) (Plot.app
                                                                                      (Plot.app (Plot.app (legal_depth J) (legal_auto X J)) (legal_auto U J)) ‹Plot x›))) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app
      (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J) (legal_auto b J)) ‹Plot x›)) (legal_auto (depth U a) J))) (Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J) ‹Plot x›) (legal_auto a J)))
      (legal_auto (depth U b) J))))
  rcases le_total (2*y) (a+b) with h|h
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := depth U b
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
     let q5 := Cash.Proof.pre a 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf (Scale.R G) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 a) q6
     let q8 := Cash.Proof.pre y 1 Cash.Proof.eps
     let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
     have q10 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q9
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 y) q7 q10
     have q12 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q11 ay
     have q13 := @Cash.Proof.cLeaf (Scale.R G) q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 y) q13
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
     have q16 := @Cash.Proof.ajs (Scale.R G) q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 b) q14 q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 yb
     have q19 := Cash.Proof.hadd _ _ _ _ _ q12 q18 (@Cash.Proof.left1 _ _ q9 _ _ q15 _ (@Cash.Proof.right0 _ _ _ q15 _ _ q15 q13 (@Cash.Proof.azl _ _ q15)) (@Cash.Proof.aj _ _ q9 q15))
     let q20 := Cash.Proof.pre (depth U y) 1 Cash.Proof.eps
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q4 q20) rfl
     have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q4 2) (@Cash.Proof.normAtom (Scale.R G) q4 (depth U y)) q21
     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q24 := 2 * y
     let q25 := q24 - a
     have q26 := @Cash.Proof.normAtom (Scale.R G) q4 (depth U q25)
     have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) q26 (@Cash.Proof.ajs _ _ _ _)
     let q28 := Cash.Proof.pre (depth U a) 1 Cash.Proof.eps
     have q29 := @Cash.Proof.cLeaf (Scale.R G) q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q30 := Cash.Proof.pre (depth U q25) 1 Cash.Proof.eps
     have q31 := @Cash.Proof.cLeaf (Scale.R G) q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q31 q29 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q33 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q20) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28))
     have q34 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ q27 q32) q33
     let q36 := a + q25
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q4 q8) rfl
     have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q4 2) (@Cash.Proof.normAtom (Scale.R G) q4 y) q38
     have q40 := @Cash.Proof.cLeaf (Scale.R G) q4 q8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ a q25 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 a) (@Cash.Proof.normSub _ _ q24 a _ q9 _ q39 q7 (@Cash.Proof.aj _ _ _ q9)) (@Cash.Proof.right1 _ _ _ q9 _ _ _ q6
       (@Cash.Proof.azr _ _ _))) q40
     have q43 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q36 q24) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q41 q40) q37
     have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ a q25 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 a) (@Cash.Proof.normSub _ _ q24 a _ q9 _ q39 q7 (@Cash.Proof.aj _ _ _ q9)) (@Cash.Proof.right1 _ _ _ q9 _ _ _ q6
       (@Cash.Proof.azr _ _ _))) (Cash.Proof.normNeg _ _ _ q39 q40) q40
     have q46 := fun (q44 : Cash.Proof.cmp Cash.Proof.Kind.gt q24 q36) => Cash.Proof.certify _ _ _ _ q45 q44
     have q48 := @Cash.Proof.mzl (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q49 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R G) q4) q48
     have q51 := fun (q47 : Cash.Proof.Holds (K := Scale.R G) Cash.Proof.Kind.gt Cash.Proof.z) => have q50 := (Cash.Proof.hadd _ _ _ _ _ q47 q49 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q50 :)
     have q54 := fun (q35 : ¬q36 = q24) => have q52 := (Or.resolve_left (Or.imp q43 q46 (Cash.Proof.neCases _ _ _ q35)) q51 :); have q53 := (Cash.Proof.hadd _ _ _ _ _ q52 (@Cash.Proof.hz (Scale.R G) q4) (@Cash.Proof.azl
       (Scale.R G) q4 Cash.Proof.z) :); (Cash.Proof.hfalse q53 :)
     have q55 := @half _ kx C qi1 X U _ _ _ a0 ay (Classical.byContradiction q54)
     have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q55
     have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q20) rfl
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q30) (@Eq.refl Bool true)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q28) rfl
     let q60 := Cash.Proof.leaf ⟨0, 1, 1⟩ q30
     have q61 := @Cash.Proof.aj (Scale.R G) q4 q60 (Cash.Proof.leaf ⟨0, 1, 1⟩ q28)
     have q62 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.node q60 (Cash.Proof.leaf ⟨0, 1, 1⟩ q28))
     have q63 := Cash.Proof.mulL _ _ _ _ _ _ q57 (Cash.Proof.mulL _ _ _ _ _ _ q58 q59 q61) q62
     have q64 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos (Scale.R G) q4 (⟨1, 0, 1⟩) rfl) q63
     have q65 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q20)
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
     have q67 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q28)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q67 rfl
     have q69 := @Cash.Proof.preL (Scale.R G) _ a Cash.Proof.eps q30 q30 1 (@Cash.Proof.epsL (Scale.R G) q4 q30)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q69 (@Eq.refl Bool true)
     let q71 := Cash.Proof.pre a 1 q30
     let q72 := Cash.Proof.pre a 1 q28
     have q73 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q71) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72)
     have q74 := Cash.Proof.mulR _ _ _ _ _ _ q66 (Cash.Proof.mulR _ _ _ _ _ _ q70 q68 q73) (@Cash.Proof.ajs _ _ _ _)
     have q75 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q20)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
     have q77 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q28)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q77 rfl
     have q79 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q30)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q79 rfl
     let q81 := Cash.Proof.pre b 1 q30
     let q82 := Cash.Proof.leaf ⟨0, 1, 1⟩ q81
     let q83 := Cash.Proof.pre b 1 q28
     let q84 := Cash.Proof.leaf ⟨0, 1, 1⟩ q83
     have q85 := Cash.Proof.mulR _ _ _ _ _ _ q80 q78 (@Cash.Proof.aj (Scale.R G) q4 q82 q84)
     let q86 := Cash.Proof.pre b 1 q20
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q88 := @Cash.Proof.aj (Scale.R G) q4 q87 (Cash.Proof.node q82 q84)
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q74 (Cash.Proof.mulR _ _ _ _ _ _ q76 q85 q88) (@Cash.Proof.ajs _ _ _ _)
     have q90 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q19 q64 q89
     have q91 := @Cash.Proof.cLeaf (Scale.R G) q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q40 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ q24 a _ q9 _ q39 q7 (@Cash.Proof.ajs _ _ _ q9)) q92
     let q94 := Cash.Proof.leaf ⟨0, 2, 0⟩ q8
     have q95 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.node q94 q15)
     have q96 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q15 q94) q95
     have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 b) q93 q96
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     have q99 := Cash.Proof.preR (depth U a) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q8)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q99 rfl
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
     have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj _ _ _ _)
     have q103 := Cash.Proof.mulL _ _ _ _ _ _ q98 q102 (@Cash.Proof.ajs _ _ _ _)
     have q104 := Cash.Proof.normMul _ _ _ _ _ q97 (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) q103
     let q105 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q106 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q105)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q106 rfl
     have q108 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q8)
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q108 rfl
     have q110 := Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@Cash.Proof.aj _ _ _ _)
     have q111 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q8) q9
     have q112 := @Cash.Proof.aLeaf (Scale.R G) q4 q5 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q113 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q5) (Cash.Proof.leaf ⟨2, 0, 0⟩ q8)
     have q114 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q7 q111) q7 (Cash.Proof.left0 _ _ _ _ _ q112 q113)
     have q115 := Cash.Proof.normMul _ _ _ _ _ q114 (@Cash.Proof.normAtom (Scale.R G) q4 q2) q110
     have q116 := Cash.Proof.normAdd _ _ _ _ _ q104 q115 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q117 := @Cash.Proof.cLeaf (Scale.R G) q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q118 := Cash.Proof.pre a 1 q105
     have q119 := @Cash.Proof.cLeaf (Scale.R G) q4 q118 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q120 := Cash.Proof.pre (depth U a) 1 q8
     have q121 := @Cash.Proof.cLeaf (Scale.R G) q4 q120 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q122 := Cash.Proof.both _ _ _ _ _ _ _ q119 q121 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q123 := Cash.Proof.both _ _ _ _ _ _ _ q122 q117 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q124 := @Cash.Proof.cLeaf (Scale.R G) q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q125 := Cash.Proof.pre q2 1 q8
     have q126 := @Cash.Proof.cLeaf (Scale.R G) q4 q125 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q127 := Cash.Proof.both _ _ _ _ _ _ _ q124 q126 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q128 := Cash.Proof.both _ _ _ _ _ _ _ q123 q127 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 b) q7 (@Cash.Proof.ajs (Scale.R G) q4 q15 q9)
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
     let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     have q134 := Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@Cash.Proof.ajs (Scale.R G) q4 q132 q133)
     let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
     have q136 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q118) (Cash.Proof.leaf ⟨2, 0, 0⟩ q120)) (Cash.Proof.node q133 q135)
     have q137 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q133 q135) q136
     have q138 := @Cash.Proof.aj (Scale.R G) q4 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
     let q139 := Cash.Proof.node q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
     have q140 := @Cash.Proof.aj (Scale.R G) q4 q139 (Cash.Proof.leaf ⟨0, 2, 0⟩ q125)
     have q141 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q118) (Cash.Proof.leaf ⟨2, 0, 0⟩ q120)) (Cash.Proof.node q133 q135)) (Cash.Proof.node q139 (Cash.Proof.leaf ⟨0, 2, 0⟩ q125))
     have q142 := Cash.Proof.both _ _ _ _ _ _ _ q137 (Cash.Proof.right0 _ _ _ _ _ q138 q140) q141
     have q143 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q129 q26 q134) (Cash.Proof.normNeg _ _ _ q116 q128) q142
     have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 rfl
     have q145 := Cash.Proof.mulL _ _ _ _ _ _ q144 q101 (@Cash.Proof.aj _ _ _ _)
     have q146 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) q145
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q106 rfl
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
     have q149 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj _ _ _ _)
     have q150 := Cash.Proof.normMul _ _ _ _ _ q11 (@Cash.Proof.normAtom (Scale.R G) q4 q2) q149
     let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
     let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q118
     let q153 := Cash.Proof.node q152 q151
     let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
     have q155 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q151 q152) (@Cash.Proof.aj (Scale.R G) q4 q153 q154)
     let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q125
     have q157 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q153 q154) q156
     have q158 := Cash.Proof.normAdd _ _ _ _ _ q146 q150 (Cash.Proof.right0 _ _ _ _ _ q155 q157)
     have q159 := @Cash.Proof.cLeaf (Scale.R G) q4 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q160 := @Cash.Proof.cLeaf (Scale.R G) q4 q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q161 := @Cash.Proof.cLeaf (Scale.R G) q4 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q162 := Cash.Proof.both _ _ _ _ _ _ _ q160 q161 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ q162 q117 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q164 := Cash.Proof.both _ _ _ _ _ _ _ q163 q159 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
     let q167 := Cash.Proof.node q165 q87
     have q168 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q87 q165) (@Cash.Proof.aj (Scale.R G) q4 q166 q167)
     let q169 := Cash.Proof.node q166 q167
     have q170 := Cash.Proof.right0 _ _ _ _ _ q168 (@Cash.Proof.aj (Scale.R G) q4 q169 q135)
     let q171 := Cash.Proof.pre a 1 q20
     let q172 := Cash.Proof.leaf ⟨0, 1, 0⟩ q171
     let q173 := Cash.Proof.leaf ⟨0, 1, 0⟩ q125
     have q174 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q169 q135) (Cash.Proof.node q172 q173)
     have q175 := Cash.Proof.both _ _ _ _ _ _ _ q170 (@Cash.Proof.aj (Scale.R G) q4 q172 q173) q174
     have q176 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ q129 (@Cash.Proof.normAtom (Scale.R G) q4 (depth U y)) (@Cash.Proof.mulL _ _ q9 q15 _ _ q87 _ q66 q76 (@Cash.Proof.ajs _ _ _ q87)))
       (Cash.Proof.normNeg _ _ _ q158 q164) q175
     have q177 := @Cash.Proof.cLeaf (Scale.R G) q4 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q178 := @Cash.Proof.cLeaf (Scale.R G) q4 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @Cash.Proof.cLeaf (Scale.R G) q4 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := @Cash.Proof.cLeaf (Scale.R G) q4 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q181 := Cash.Proof.both _ _ _ _ _ _ _ q179 q180 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 q181 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q183 := Cash.Proof.both _ _ _ _ _ _ _ q182 q177 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q184 := @Cash.Proof.cLeaf (Scale.R G) q4 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @Cash.Proof.cLeaf (Scale.R G) q4 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q186 := Cash.Proof.both _ _ _ _ _ _ _ q184 q185 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q187 := Cash.Proof.both _ _ _ _ _ _ _ q183 q186 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q188 := @Cash.Proof.left1 (Scale.R G) _ q133 q135 q154 Cash.Proof.z q133 q177 (@Cash.Proof.azr (Scale.R G) q4 q133)
     have q189 := @Cash.Proof.aLeaf (Scale.R G) q4 q118 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q190 := @Cash.Proof.aLeaf (Scale.R G) q4 q120 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q191 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     have q192 := Cash.Proof.right0 _ _ _ _ _ q190 (@Cash.Proof.aj (Scale.R G) q4 q165 q191)
     let q193 := Cash.Proof.node q165 q191
     have q194 := Cash.Proof.both _ _ _ _ _ _ _ q189 q192 (@Cash.Proof.aj (Scale.R G) q4 q166 q193)
     let q195 := Cash.Proof.node q166 q193
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q194 q188 (@Cash.Proof.aj (Scale.R G) q4 q195 q133)
     have q197 := @Cash.Proof.aLeaf (Scale.R G) q4 q125 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q198 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
     have q199 := Cash.Proof.right1 _ _ _ _ _ q197 (@Cash.Proof.aj (Scale.R G) q4 q198 q173)
     let q200 := Cash.Proof.node q198 q173
     have q201 := Cash.Proof.left1 _ _ _ _ _ q199 (@Cash.Proof.aj (Scale.R G) q4 q139 q200)
     have q202 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q195 q133) (Cash.Proof.node q139 q200)
     have q203 := Cash.Proof.normSub _ _ _ _ _ q143 (Cash.Proof.normNeg _ _ _ q176 q187) (Cash.Proof.both _ _ _ _ _ _ _ q196 q201 q202)
     have q205 := @Cash.Proof.aLeaf (Scale.R G) q4 q5 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q206 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q5) q94
     have q207 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 a) q93 (Cash.Proof.right0 _ _ _ _ _ q205 q206)
     have q209 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q5) rfl
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q8) rfl
     have q211 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
     have q213 := Cash.Proof.both _ _ _ _ _ _ _ q91 q13 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q215 := fun (q204 : ¬a ≤ q25) => have q208 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q207 (Cash.Proof.negLE _ _ _ q204) :); have q212 := (Cash.Proof.hmul _ _ _ _ _ q208 (@Cash.Proof.hpos (Scale.R G) q4 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q209 q210 q211) :); have q214 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q212 q213 :); (Cash.Proof.hfalse q214 :)
     have q217 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q24 _ q94 _ (@Cash.Proof.normAdd _ _ a b _ q15 _ (@Cash.Proof.normAtom (Scale.R G) q4 a) (@Cash.Proof.normAtom (Scale.R G) q4 b)
       (@Cash.Proof.aj _ _ _ q15)) (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.left0 _ _ _ q15 q94 _ _ (@Cash.Proof.aj _ _ _ q94) (@Cash.Proof.aj _ _ _ q15))) h
     have q218 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q219 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 b) q218
     have q220 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q7 q111) q219 (@Cash.Proof.aj _ _ _ _)
     have q223 := fun (q216 : ¬q25 ≤ b) => have q221 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q220 (Cash.Proof.negLE _ _ _ q216) :); have q222 := (Cash.Proof.hadd _ _ _ _ _ q217 q221 (@Cash.Proof.both _ _ _ q15 _ _ _ _ _
       (@Cash.Proof.both _ _ _ q94 q9 _ _ _ _ q6 (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) q218 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q222 :)
     have q224 := f _ (Classical.byContradiction q215) (Classical.byContradiction q223)
     have q225 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q203 q224
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q118) rfl
     have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q120) rfl
     have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q86) rfl
     have q229 := Cash.Proof.mulL _ _ _ _ _ _ q227 q228 (@Cash.Proof.aj _ _ _ _)
     let q230 := Cash.Proof.leaf ⟨1, 0, 1⟩ q118
     let q231 := Cash.Proof.leaf ⟨0, 1, 1⟩ q86
     let q232 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q120) q231
     have q233 := Cash.Proof.mulL _ _ _ _ _ _ q226 q229 (@Cash.Proof.aj (Scale.R G) q4 q230 q232)
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q81) (@Eq.refl Bool true)
     let q235 := Cash.Proof.leaf ⟨1, 0, 1⟩ q81
     have q236 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q230 q232) q235
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q71) (@Eq.refl Bool true)
     have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q72) rfl
     let q239 := Cash.Proof.leaf ⟨0, 1, 1⟩ q71
     let q240 := Cash.Proof.leaf ⟨0, 1, 1⟩ q72
     have q241 := Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@Cash.Proof.aj (Scale.R G) q4 q239 q240)
     have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q171) rfl
     have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q125) rfl
     have q244 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.aj _ _ _ _)
     let q245 := Cash.Proof.node q239 q240
     let q246 := Cash.Proof.leaf ⟨1, 0, 1⟩ q171
     have q247 := @Cash.Proof.aj (Scale.R G) q4 q245 (Cash.Proof.node q246 (Cash.Proof.leaf ⟨0, 1, 1⟩ q125))
     have q248 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q233 q234 q236) (Cash.Proof.mulL _ _ _ _ _ _ q241 q244 q247) (@Cash.Proof.aj _ _ _ _)
     have q249 := Cash.Proof.hmul _ _ _ _ _ q225 (@Cash.Proof.hpos (Scale.R G) q4 (⟨1, 0, 1⟩) rfl) q248
     let q250 := Cash.Proof.pre (depth U x) 1 Cash.Proof.eps
     have q251 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q250)
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q251 rfl
     have q253 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q250)
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
     have q255 := Cash.Proof.mulL _ _ _ _ _ _ q252 q254 (@Cash.Proof.aj _ _ _ _)
     have q256 := Cash.Proof.normMul _ _ _ _ _ q129 (@Cash.Proof.normAtom (Scale.R G) q4 (depth U x)) q255
     have q257 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q258 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 x) q257
     have q259 := @Cash.Proof.aj (Scale.R G) q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     have q260 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 b) q258 q259
     have q261 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q28)
     have q262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q261 rfl
     have q263 := Cash.Proof.mulL _ _ _ _ _ _ q101 q262 (@Cash.Proof.ajs _ _ q154 _)
     have q264 := Cash.Proof.normMul _ _ _ _ _ q260 (@Cash.Proof.normAtom (Scale.R G) q4 (depth U a)) q263
     have q265 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) q9
     have q266 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 x) q7 q265
     have q267 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q105)
     have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
     have q269 := Cash.Proof.mulL _ _ _ _ _ _ q147 q268 (@Cash.Proof.aj _ _ q152 _)
     have q270 := Cash.Proof.normMul _ _ _ _ _ q266 (@Cash.Proof.normAtom (Scale.R G) q4 q2) q269
     have q271 := Cash.Proof.normAdd _ _ _ _ _ q264 q270 (@Cash.Proof.right0 _ _ q152 _ _ _ _ (@Cash.Proof.ajs _ _ _ q152) (@Cash.Proof.aj _ _ _ _))
     let q272 := Cash.Proof.pre x 1 q105
     have q273 := @Cash.Proof.cLeaf (Scale.R G) q4 q272 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q274 := Cash.Proof.pre x 1 q28
     have q275 := @Cash.Proof.cLeaf (Scale.R G) q4 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q276 := Cash.Proof.both _ _ _ _ _ _ _ q275 q117 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q277 := Cash.Proof.both _ _ _ _ _ _ _ q160 q276 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q278 := Cash.Proof.both _ _ _ _ _ _ _ q277 q273 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q279 := Cash.Proof.normSub _ _ _ _ _ q256 (Cash.Proof.normNeg _ _ _ q271 q278) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q166 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q166 _))
       (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     let q280 := Cash.Proof.node q151 q191
     have q281 := Cash.Proof.right0 _ _ _ _ _ q178 (@Cash.Proof.azl (Scale.R G) q4 q280)
     let q282 := Cash.Proof.leaf ⟨1, 0, 0⟩ q274
     have q283 := Cash.Proof.left1 _ _ _ _ _ q177 (@Cash.Proof.azr (Scale.R G) q4 q282)
     let q284 := Cash.Proof.pre a 1 q250
     let q285 := Cash.Proof.leaf ⟨0, 1, 0⟩ q284
     have q286 := Cash.Proof.left1 _ _ _ _ _ q283 (@Cash.Proof.aj (Scale.R G) q4 q285 q282)
     let q287 := Cash.Proof.node q285 q282
     have q288 := Cash.Proof.both _ _ _ _ _ _ _ q281 q286 (@Cash.Proof.aj (Scale.R G) q4 q280 q287)
     let q289 := Cash.Proof.pre b 1 q250
     let q290 := Cash.Proof.leaf ⟨1, 0, 0⟩ q289
     let q291 := Cash.Proof.node q290 q198
     have q292 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q290 q198) (@Cash.Proof.aj (Scale.R G) q4 q291 q156)
     let q293 := Cash.Proof.leaf ⟨0, 1, 0⟩ q272
     let q294 := Cash.Proof.node q291 q156
     have q295 := Cash.Proof.left1 _ _ _ _ _ q292 (@Cash.Proof.aj (Scale.R G) q4 q293 q294)
     have q296 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q280 q287) (Cash.Proof.node q293 q294)
     have q297 := Cash.Proof.normSub _ _ _ _ _ q279 (Cash.Proof.normNeg _ _ _ q176 q187) (Cash.Proof.both _ _ _ _ _ _ _ q288 q295 q296)
     have q298 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q297 (f _ ax xb)
     have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q120) rfl
     have q300 := Cash.Proof.mulL _ _ _ _ _ _ q299 q228 (@Cash.Proof.aj _ _ _ q231)
     have q301 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q284) rfl
     have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q274) rfl
     have q303 := Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@Cash.Proof.aj _ _ _ _)
     let q304 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q120) q231
     have q305 := @Cash.Proof.aj (Scale.R G) q4 q304 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q284) (Cash.Proof.leaf ⟨1, 0, 1⟩ q274))
     have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q272) rfl
     have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q125) rfl
     have q308 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q289) rfl
     have q309 := Cash.Proof.mulL _ _ _ _ _ _ q308 q242 (@Cash.Proof.aj _ _ _ q246)
     let q310 := Cash.Proof.leaf ⟨1, 0, 1⟩ q125
     have q311 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q289) q246) q310
     have q312 := Cash.Proof.mulL _ _ _ _ _ _ q306 (Cash.Proof.mulL _ _ _ _ _ _ q309 q307 q311) (@Cash.Proof.aj _ _ _ _)
     have q313 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q300 q303 q305) q312 (@Cash.Proof.aj _ _ _ _)
     have q314 := Cash.Proof.hmul _ _ _ _ _ q298 (@Cash.Proof.hpos (Scale.R G) q4 (⟨1, 0, 1⟩) rfl) q313
     have q315 := @Cash.Proof.cLeaf (Scale.R G) q4 q284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q316 := @Cash.Proof.cLeaf (Scale.R G) q4 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q317 := Cash.Proof.both _ _ _ _ _ _ _ q315 q316 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     let q318 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q274) q154
     let q319 := Cash.Proof.leaf ⟨1, 0, 0⟩ q284
     let q320 := Cash.Proof.node q319 q318
     have q321 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q318 q319) (@Cash.Proof.aj (Scale.R G) q4 q152 q320)
     let q322 := Cash.Proof.leaf ⟨1, 0, 0⟩ q272
     let q323 := Cash.Proof.leaf ⟨0, 1, 0⟩ q289
     have q324 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q152 q320) (Cash.Proof.node q322 q323)
     have q325 := Cash.Proof.both _ _ _ _ _ _ _ q321 (@Cash.Proof.aj (Scale.R G) q4 q322 q323) q324
     have q326 := Cash.Proof.normSub _ _ _ _ _ q271 (Cash.Proof.normNeg _ _ _ q256 q317) q325
     have q328 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q118) rfl
     have q329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q284) rfl
     have q330 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q274) rfl
     have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q83) rfl
     have q332 := Cash.Proof.mulL _ _ _ _ _ _ q330 q331 (@Cash.Proof.aj _ _ _ _)
     let q333 := Cash.Proof.leaf ⟨1, 0, 1⟩ q284
     let q334 := Cash.Proof.leaf ⟨1, 0, 1⟩ q83
     let q335 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q274) q334
     have q336 := Cash.Proof.mulL _ _ _ _ _ _ q329 q332 (@Cash.Proof.aj (Scale.R G) q4 q333 q335)
     have q337 := Cash.Proof.mulL _ _ _ _ _ _ q328 q336 (@Cash.Proof.aj _ _ _ _)
     have q338 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q272) rfl
     have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q4 q289) rfl
     have q340 := Cash.Proof.mulL _ _ _ _ _ _ q338 q339 (@Cash.Proof.aj _ _ _ _)
     let q341 := Cash.Proof.leaf ⟨0, 1, 1⟩ q118
     have q342 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q341 (Cash.Proof.node q333 q335)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q272) (Cash.Proof.leaf ⟨0, 1, 1⟩ q289))
     have q344 := @Cash.Proof.cLeaf (Scale.R G) q4 q284 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q345 := @Cash.Proof.cLeaf (Scale.R G) q4 q274 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q346 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q274) q334 (Cash.Proof.leaf ⟨1, 0, 1⟩ q274) Cash.Proof.z q334 q345 (@Cash.Proof.azl (Scale.R G) q4 q334)
     have q347 := Cash.Proof.both _ _ _ _ _ _ _ q344 q346 (@Cash.Proof.azl (Scale.R G) q4 q334)
     have q348 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q341 q304) q334
     have q349 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q304 q341) q347 q348
     have q350 := @Cash.Proof.cLeaf (Scale.R G) q4 q272 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q351 := @Cash.Proof.cLeaf (Scale.R G) q4 q289 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q352 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q289) q246 (Cash.Proof.leaf ⟨0, 1, 1⟩ q289) Cash.Proof.z q246 q351 (@Cash.Proof.azl (Scale.R G) q4 q246)
     have q353 := Cash.Proof.left0 _ _ _ _ _ q352 (@Cash.Proof.aj (Scale.R G) q4 q246 q310)
     have q354 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.node q246 q310)
     have q355 := Cash.Proof.both _ _ _ _ _ _ _ q349 (Cash.Proof.both _ _ _ _ _ _ _ q350 q353 q354) (@Cash.Proof.aj _ _ _ _)
     have q357 := @Cash.Proof.cLeaf (Scale.R G) q4 q118 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q358 := @Cash.Proof.cLeaf (Scale.R G) q4 q120 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q359 := @Cash.Proof.aLeaf (Scale.R G) q4 q86 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q360 := Cash.Proof.both _ _ _ _ _ _ _ q358 q359 (@Cash.Proof.azl (Scale.R G) q4 q191)
     have q361 := Cash.Proof.both _ _ _ _ _ _ _ q357 q360 (@Cash.Proof.azl (Scale.R G) q4 q191)
     let q362 := Cash.Proof.node q235 q334
     have q363 := Cash.Proof.both _ _ _ _ _ _ _ q361 (@Cash.Proof.aj (Scale.R G) q4 q235 q334) (@Cash.Proof.aj (Scale.R G) q4 q191 q362)
     have q364 := @Cash.Proof.aLeaf (Scale.R G) q4 q171 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q365 := @Cash.Proof.cLeaf (Scale.R G) q4 q125 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q366 := Cash.Proof.both _ _ _ _ _ _ _ q364 q365 (@Cash.Proof.azr (Scale.R G) q4 q198)
     have q367 := Cash.Proof.left1 _ _ _ _ _ q366 (@Cash.Proof.aj (Scale.R G) q4 q245 q198)
     have q368 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q191 q362) (Cash.Proof.node q245 q198)
     have q370 := @Cash.Proof.cLeaf (Scale.R G) q4 q81 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q371 := @Cash.Proof.cLeaf (Scale.R G) q4 q83 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q372 := @Cash.Proof.both (Scale.R G) _ q82 q84 q235 q334 Cash.Proof.z Cash.Proof.z Cash.Proof.z q370 q371 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q373 := @Cash.Proof.both (Scale.R G) _ q87 (Cash.Proof.node q82 q84) q191 q362 Cash.Proof.z Cash.Proof.z Cash.Proof.z q180 q372 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q374 := @Cash.Proof.cLeaf (Scale.R G) q4 q71 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q375 := @Cash.Proof.cLeaf (Scale.R G) q4 q72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q376 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 1⟩ q71) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72) q239 q240 Cash.Proof.z Cash.Proof.z Cash.Proof.z q374 q375 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q377 := Cash.Proof.both _ _ _ _ _ _ _ q376 q184 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q378 := Cash.Proof.both _ _ _ _ _ _ _ q373 q377 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q380 := fun (q1 : ¬(b - x) * depth U a + (x - a) * q2 ≤ (b - a) * depth U x) => have q327 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q326 (@Cash.Proof.negLE _ _ _ _ q1) :); have q343 := (Cash.Proof.hmul _ _ _ _ _ q327
       (@Cash.Proof.hpos (Scale.R G) q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q337 q340 q342) :); have q356 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q314 q343 q355 :);
       have q369 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q249 q356 (Cash.Proof.both _ _ _ _ _ _ _ q363 q367 q368) :); have q379 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q90 q369 q378 :);
       (Cash.Proof.hfalse q379 :)
     exact Classical.byContradiction q380)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Scale.instIsStrictOrderedRingR G
     let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     let q4 := Cash.Proof.pre y 1 Cash.Proof.eps
     have q5 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 y) q5
     let q7 := Cash.Proof.pre b 1 Cash.Proof.eps
     let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q9 := @Cash.Proof.ajs (Scale.R G) q3 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q6 q9
     have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q10 yb
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q4) rfl
     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q7) rfl
     have q14 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4) (Cash.Proof.leaf ⟨2, 0, 0⟩ q7)
     have q15 := Cash.Proof.hmul _ _ _ _ _ q11 (@Cash.Proof.hpos (Scale.R G) q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q12 q13 q14)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q3 q4) rfl
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q3 2) (@Cash.Proof.normAtom (Scale.R G) q3 y) q16
     have q18 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := @Cash.Proof.cLeaf (Scale.R G) q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ a b _ q8 _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normAtom (Scale.R G) q3 b) (@Cash.Proof.aj _ _ _ q8)) q20
     let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q4
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
     have q25 := @Cash.Proof.aj (Scale.R G) q3 q24 (Cash.Proof.node q22 q23)
     have q26 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q3 q22 q23) q25
     have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q21 q26) h
     have q28 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q29 := @Cash.Proof.aLeaf (Scale.R G) q3 q7 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl (Scale.R G) q3 q8)
     have q31 := Cash.Proof.right1 _ _ _ _ _ q30 (@Cash.Proof.aj (Scale.R G) q3 q24 q8)
     have q32 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q15 q27 q31
     let q33 := Cash.Proof.pre (depth U y) 1 Cash.Proof.eps
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q3 q33) rfl
     have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q3 2) (@Cash.Proof.normAtom (Scale.R G) q3 (depth U y)) q34
     have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q37 := 2 * y
     let q38 := q37 - b
     have q39 := @Cash.Proof.normAtom (Scale.R G) q3 (depth U q38)
     have q40 := Cash.Proof.normAdd _ _ _ _ _ q39 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U b)) (@Cash.Proof.ajs _ _ _ _)
     let q41 := Cash.Proof.pre (depth U b) 1 Cash.Proof.eps
     have q42 := @Cash.Proof.cLeaf (Scale.R G) q3 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q43 := Cash.Proof.pre (depth U q38) 1 Cash.Proof.eps
     have q44 := @Cash.Proof.cLeaf (Scale.R G) q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := Cash.Proof.both _ _ _ _ _ _ _ q42 q44 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
     have q47 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q33) q46
     have q48 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q33) q46)
     have q49 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q40 q45) (Cash.Proof.right1 _ _ _ _ _ q47 q48)
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q52 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 a) q51 q52
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 a0
     have q55 := @Cash.Proof.cLeaf (Scale.R G) q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ q37 b q22 q23 _ q17 (@Cash.Proof.normNeg _ _ b q8 q23 (@Cash.Proof.normAtom (Scale.R G) q3 b) q19) (@Cash.Proof.ajs _ _ q22 q23)) q57
     have q59 := @Cash.Proof.azl (Scale.R G) q3 (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ q4))
     have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) q58 q59
     have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q37 _ q22 _ _ q17 q21 (@Cash.Proof.ajs _ _ q22 _)) h
     have q63 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.azr (Scale.R G) q3 q24)
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q63 q56 (@Cash.Proof.azr (Scale.R G) q3 q24)
     have q66 := fun (q50 : ¬0 ≤ q38) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 (Cash.Proof.negLE _ _ _ q50) :); have q65 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54
       (Cash.Proof.hadd _ _ _ _ _ q62 q61 q64) q18 :); (Cash.Proof.hfalse q65 :)
     have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q19
     have q69 := Cash.Proof.normSub _ _ _ _ _ q17 q68 (@Cash.Proof.ajs (Scale.R G) q3 q22 q23)
     have q70 := @Cash.Proof.aLeaf (Scale.R G) q3 q4 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
     have q72 := Cash.Proof.left1 _ _ _ _ _ q70 (@Cash.Proof.aj (Scale.R G) q3 q23 q71)
     have q74 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q19 q74 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ b y q8 _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q6 (@Cash.Proof.aj _ _ q8 _)) yb
     have q78 := fun (q67 : ¬q38 ≤ y) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q69 q6 q72) (Cash.Proof.negLE _ _ _ q67) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q76 q73 q75) :)
     let q80 := q38 + b
     have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ q38 b _ q8 q22 q69 (@Cash.Proof.normAtom (Scale.R G) q3 b) (@Cash.Proof.left0 _ _ q23 q22 q8 _ q22 q55 (@Cash.Proof.azl _ _ q22))) q56
     have q84 := fun (q81 : Cash.Proof.cmp Cash.Proof.Kind.gt q80 q37) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q82 q56) q81
     have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ q38 b _ q8 q22 q69 (@Cash.Proof.normAtom (Scale.R G) q3 b) (@Cash.Proof.left0 _ _ q23 q22 q8 _ q22 q55 (@Cash.Proof.azl _ _ q22))) (Cash.Proof.normNeg _ _ _ q17 q56) q56
     have q87 := fun (q85 : Cash.Proof.cmp Cash.Proof.Kind.gt q37 q80) => Cash.Proof.certify _ _ _ _ q86 q85
     have q89 := @Cash.Proof.mzl (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q90 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Scale.R G) q3) q89
     have q92 := fun (q88 : Cash.Proof.Holds (K := Scale.R G) Cash.Proof.Kind.gt Cash.Proof.z) => have q91 := (Cash.Proof.hadd _ _ _ _ _ q88 q90 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q91 :)
     have q95 := fun (q79 : ¬q80 = q37) => have q93 := (Or.resolve_left (Or.imp q84 q87 (Cash.Proof.neCases _ _ _ q79)) q92 :); have q94 := (Cash.Proof.hadd _ _ _ _ _ q93 (@Cash.Proof.hz (Scale.R G) q3) (@Cash.Proof.azl
       (Scale.R G) q3 Cash.Proof.z) :); (Cash.Proof.hfalse q94 :)
     have q96 := @half _ kx C qi1 X U _ _ _ (Classical.byContradiction q66) (Classical.byContradiction q78) (Classical.byContradiction q95)
     have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 q96
     have q98 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q41)
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q98 rfl
     have q100 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q33)
     have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q100 rfl
     have q102 := @Cash.Proof.preL (Scale.R G) _ a Cash.Proof.eps q43 q43 1 (@Cash.Proof.epsL (Scale.R G) q3 q43)
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q102 (@Eq.refl Bool true)
     let q104 := Cash.Proof.pre a 1 q33
     let q105 := Cash.Proof.pre a 1 q43
     let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
     have q107 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q104) q106
     have q108 := Cash.Proof.mulR _ _ _ _ _ _ q99 (Cash.Proof.mulR _ _ _ _ _ _ q101 q103 q107) (@Cash.Proof.aj _ _ _ _)
     have q109 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q41)
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 rfl
     have q111 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q33)
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q111 rfl
     have q113 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q43)
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q113 rfl
     let q115 := Cash.Proof.pre b 1 q33
     let q116 := Cash.Proof.leaf ⟨2, 0, 0⟩ q115
     let q117 := Cash.Proof.pre b 1 q43
     let q118 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
     have q119 := Cash.Proof.mulR _ _ _ _ _ _ q112 q114 (@Cash.Proof.aj (Scale.R G) q3 q116 q118)
     let q120 := Cash.Proof.pre b 1 q41
     let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
     have q122 := @Cash.Proof.ajs (Scale.R G) q3 q121 (Cash.Proof.node q116 q118)
     have q123 := Cash.Proof.mulL _ _ _ _ _ _ q108 (Cash.Proof.mulR _ _ _ _ _ _ q110 q119 q122) (@Cash.Proof.both _ _ _ _ _ q121 _ _ _ (@Cash.Proof.right0 _ _ q116 q118 _ _ _ (@Cash.Proof.aj _ _ _ q116) (@Cash.Proof.aj _ _ _ q118))
       (@Cash.Proof.left0 _ _ q106 _ q121 _ _ (@Cash.Proof.aj _ _ q106 q121) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
     have q124 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q32 q97 q123
     have q125 := Cash.Proof.preR (depth U a) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q4)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q125 rfl
     let q127 := Cash.Proof.pre (depth U a) 1 Cash.Proof.eps
     have q128 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q127)
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q128 rfl
     have q130 := Cash.Proof.mulL _ _ _ _ _ _ q126 q129 (@Cash.Proof.aj _ _ _ _)
     have q131 := Cash.Proof.both _ _ _ _ _ _ _ q56 q55 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ q37 b q22 q23 _ q17 q68 (@Cash.Proof.aj (Scale.R G) q3 q22 q23)) q131
     have q133 := @Cash.Proof.aLeaf (Scale.R G) q3 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q134 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q132 (Cash.Proof.right1 _ _ _ _ _ q133 q14)
     have q135 := Cash.Proof.normMul _ _ _ _ _ q134 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U a)) q130
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q98 rfl
     have q137 := Cash.Proof.preR (depth U b) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q4)
     have q138 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q137 rfl
     have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q109 rfl
     have q140 := Cash.Proof.mulL _ _ _ _ _ _ q138 q139 (@Cash.Proof.ajs _ _ _ q121)
     let q141 := Cash.Proof.pre a 1 q41
     let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
     let q143 := Cash.Proof.pre (depth U b) 1 q4
     have q144 := @Cash.Proof.aj (Scale.R G) q3 q142 (Cash.Proof.node q121 (Cash.Proof.leaf ⟨2, 0, 0⟩ q143))
     have q145 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ q38 a _ q24 _ (@Cash.Proof.normSub _ _ q37 b q22 q23 _ q17 q68 (@Cash.Proof.aj (Scale.R G) q3 q22 q23)) (@Cash.Proof.normNeg _ _ a _ q24 (@Cash.Proof.normAtom
       (Scale.R G) q3 a) q18) (@Cash.Proof.ajs _ _ _ q24)) (@Cash.Proof.normAtom (Scale.R G) q3 (depth U b)) (Cash.Proof.mulL _ _ _ _ _ _ q136 q140 q144)
     have q146 := Cash.Proof.normAdd _ _ _ _ _ q135 q145 (@Cash.Proof.right0 _ _ q142 _ _ _ _ (@Cash.Proof.left0 _ _ _ _ q142 _ _ (@Cash.Proof.ajs _ _ _ q142) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
     let q147 := Cash.Proof.pre b 1 q127
     have q148 := @Cash.Proof.cLeaf (Scale.R G) q3 q147 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q149 := @Cash.Proof.cLeaf (Scale.R G) q3 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q150 := Cash.Proof.pre (depth U a) 1 q4
     have q151 := @Cash.Proof.cLeaf (Scale.R G) q3 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q152 := Cash.Proof.both _ _ _ _ _ _ _ q149 q151 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q148 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q154 := @Cash.Proof.cLeaf (Scale.R G) q3 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q155 := @Cash.Proof.cLeaf (Scale.R G) q3 q143 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q156 := Cash.Proof.both _ _ _ _ _ _ _ q154 q155 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q157 := Cash.Proof.both _ _ _ _ _ _ _ q153 q156 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 a) q18
     have q159 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q158 (@Cash.Proof.ajs (Scale.R G) q3 q8 q24)
     have q160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 rfl
     have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
     let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
     have q164 := Cash.Proof.mulL _ _ _ _ _ _ q160 q161 (@Cash.Proof.ajs (Scale.R G) q3 q162 q163)
     let q165 := Cash.Proof.leaf ⟨0, 2, 0⟩ q147
     let q166 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
     let q167 := Cash.Proof.node q166 (Cash.Proof.leaf ⟨2, 0, 0⟩ q150)
     let q168 := Cash.Proof.node q163 q165
     have q169 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q3 q163 q165) (@Cash.Proof.aj (Scale.R G) q3 q167 q168)
     let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     let q171 := Cash.Proof.node q162 q170
     let q172 := Cash.Proof.leaf ⟨0, 2, 0⟩ q143
     have q173 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q3 q162 q170) (@Cash.Proof.aj (Scale.R G) q3 q171 q172)
     have q174 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q167 q168) (Cash.Proof.node q171 q172)
     have q175 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q159 q39 q164) (Cash.Proof.normNeg _ _ _ q146 q157) (Cash.Proof.both _ _ _ _ _ _ _ q169 q173 q174)
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
     have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
     have q178 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj _ _ _ _)
     have q179 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U a)) q178
     have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 y) q158 (@Cash.Proof.ajs (Scale.R G) q3 q71 q24)
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
     have q182 := Cash.Proof.mulL _ _ _ _ _ _ q136 q181 (@Cash.Proof.aj _ _ q142 _)
     have q183 := Cash.Proof.normMul _ _ _ _ _ q180 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U b)) q182
     let q184 := Cash.Proof.leaf ⟨0, 1, 0⟩ q150
     let q185 := Cash.Proof.node q142 q184
     let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q147
     have q187 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q184 q142) (@Cash.Proof.aj (Scale.R G) q3 q185 q186)
     let q188 := Cash.Proof.leaf ⟨1, 0, 0⟩ q143
     have q189 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q185 q186) q188
     have q190 := Cash.Proof.normAdd _ _ _ _ _ q179 q183 (Cash.Proof.right0 _ _ _ _ _ q187 q189)
     have q191 := @Cash.Proof.cLeaf (Scale.R G) q3 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q192 := @Cash.Proof.cLeaf (Scale.R G) q3 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q193 := @Cash.Proof.cLeaf (Scale.R G) q3 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q194 := Cash.Proof.both _ _ _ _ _ _ _ q149 q193 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q195 := Cash.Proof.both _ _ _ _ _ _ _ q194 q192 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q196 := Cash.Proof.both _ _ _ _ _ _ _ q195 q191 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     let q197 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
     let q198 := Cash.Proof.leaf ⟨1, 0, 0⟩ q150
     let q199 := Cash.Proof.node q198 q197
     have q200 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q197 q198) (@Cash.Proof.aj (Scale.R G) q3 q166 q199)
     let q201 := Cash.Proof.node q166 q199
     let q202 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
     have q203 := Cash.Proof.right0 _ _ _ _ _ q200 (@Cash.Proof.aj (Scale.R G) q3 q201 q202)
     let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     let q205 := Cash.Proof.leaf ⟨0, 1, 0⟩ q143
     have q206 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q201 q202) (Cash.Proof.node q204 q205)
     have q207 := Cash.Proof.both _ _ _ _ _ _ _ q203 (@Cash.Proof.aj (Scale.R G) q3 q204 q205) q206
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q100 rfl
     have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
     have q210 := Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@Cash.Proof.ajs (Scale.R G) q3 q204 q197)
     have q211 := Cash.Proof.normMul _ _ _ _ _ q159 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U y)) q210
     have q212 := Cash.Proof.normSub _ _ _ _ _ q211 (Cash.Proof.normNeg _ _ _ q190 q196) q207
     have q213 := @Cash.Proof.cLeaf (Scale.R G) q3 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q214 := @Cash.Proof.cLeaf (Scale.R G) q3 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q215 := @Cash.Proof.cLeaf (Scale.R G) q3 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q216 := @Cash.Proof.cLeaf (Scale.R G) q3 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q217 := Cash.Proof.both _ _ _ _ _ _ _ q215 q216 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q218 := Cash.Proof.both _ _ _ _ _ _ _ q214 q217 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q219 := Cash.Proof.both _ _ _ _ _ _ _ q218 q213 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q220 := @Cash.Proof.cLeaf (Scale.R G) q3 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q221 := @Cash.Proof.cLeaf (Scale.R G) q3 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q222 := Cash.Proof.both _ _ _ _ _ _ _ q220 q221 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q223 := Cash.Proof.both _ _ _ _ _ _ _ q219 q222 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q224 := @Cash.Proof.aLeaf (Scale.R G) q3 q150 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q225 := Cash.Proof.leaf ⟨0, 1, 0⟩ q115
     have q226 := Cash.Proof.right0 _ _ _ _ _ q224 (@Cash.Proof.aj (Scale.R G) q3 q198 q225)
     let q227 := Cash.Proof.node q198 q225
     have q228 := Cash.Proof.both _ _ _ _ _ _ _ q214 q226 (@Cash.Proof.azl (Scale.R G) q3 q227)
     have q229 := @Cash.Proof.aLeaf (Scale.R G) q3 q147 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q230 := Cash.Proof.node q163 q202
     have q231 := @Cash.Proof.left1 (Scale.R G) _ q163 q165 q186 q202 q230 q229 (@Cash.Proof.aj (Scale.R G) q3 q163 q202)
     have q232 := Cash.Proof.both _ _ _ _ _ _ _ q228 q231 (@Cash.Proof.aj (Scale.R G) q3 q227 q230)
     have q233 := @Cash.Proof.aLeaf (Scale.R G) q3 q143 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q234 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     have q235 := Cash.Proof.right1 _ _ _ _ _ q233 (@Cash.Proof.aj (Scale.R G) q3 q234 q205)
     let q236 := Cash.Proof.node q234 q205
     have q237 := Cash.Proof.left1 _ _ _ _ _ q235 (@Cash.Proof.aj (Scale.R G) q3 q171 q236)
     have q238 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q227 q230) (Cash.Proof.node q171 q236)
     have q239 := Cash.Proof.normSub _ _ _ _ _ q175 (Cash.Proof.normNeg _ _ _ q212 q223) (Cash.Proof.both _ _ _ _ _ _ _ q232 q237 q238)
     have q243 := fun (q240 : ¬a ≤ q38) => have q241 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ a q38 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 a) q58 (@Cash.Proof.right0 _ _ q8 _ _ _ _
       (@Cash.Proof.aj _ _ _ q8) (@Cash.Proof.aj _ _ _ _))) (Cash.Proof.negLE _ _ _ q240) :); have q242 := (Cash.Proof.hadd _ _ _ _ _ q62 q241 (@Cash.Proof.both _ _ _ q22 _ _ _ _ _ (@Cash.Proof.both _ _ q24 q23 _ q8 _ _ _
       (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) q55 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) q56 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q242 :)
     have q245 := Cash.Proof.normSub _ _ _ _ _ q17 q68 (@Cash.Proof.aj (Scale.R G) q3 q22 q23)
     have q246 := @Cash.Proof.aLeaf (Scale.R G) q3 q7 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q247 := @Cash.Proof.aj (Scale.R G) q3 q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7)
     have q248 := Cash.Proof.normSub _ _ _ _ _ q245 q68 (Cash.Proof.left1 _ _ _ _ _ q246 q247)
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q4) rfl
     have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q7) rfl
     have q252 := Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj (Scale.R G) q3 q71 q23)
     have q254 := Cash.Proof.both _ _ _ _ _ _ _ q74 q19 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q256 := fun (q244 : ¬q38 ≤ b) => have q249 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q248 (Cash.Proof.negLE _ _ _ q244) :); have q253 := (Cash.Proof.hmul _ _ _ _ _ q249 (@Cash.Proof.hpos (Scale.R G) q3
       (⟨1, 0, 1⟩) rfl) q252 :); have q255 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q253 q254 :); (Cash.Proof.hfalse q255 :)
     have q257 := f _ (Classical.byContradiction q243) (Classical.byContradiction q256)
     have q258 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q239 q257
     have q259 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre x 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q260 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 x) q259
     have q261 := @Cash.Proof.aj (Scale.R G) q3 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps))
     have q262 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 b) q260 q261
     have q263 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q127)
     have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q263 rfl
     have q265 := Cash.Proof.mulL _ _ _ _ _ _ q177 q264 (@Cash.Proof.ajs _ _ q186 _)
     have q266 := Cash.Proof.normMul _ _ _ _ _ q262 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U a)) q265
     have q267 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 Cash.Proof.eps)) q24
     have q268 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 x) q158 q267
     have q269 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q41)
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q269 rfl
     have q271 := Cash.Proof.mulL _ _ _ _ _ _ q136 q270 (@Cash.Proof.aj _ _ q142 _)
     have q272 := Cash.Proof.normMul _ _ _ _ _ q268 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U b)) q271
     have q273 := Cash.Proof.normAdd _ _ _ _ _ q266 q272 (@Cash.Proof.right0 _ _ q142 _ _ _ _ (@Cash.Proof.ajs _ _ _ q142) (@Cash.Proof.aj _ _ _ _))
     let q274 := Cash.Proof.pre (depth U x) 1 Cash.Proof.eps
     have q275 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q274)
     have q276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q275 rfl
     have q277 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q274)
     have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
     have q279 := Cash.Proof.mulL _ _ _ _ _ _ q276 q278 (@Cash.Proof.aj _ _ _ _)
     have q280 := Cash.Proof.normMul _ _ _ _ _ q159 (@Cash.Proof.normAtom (Scale.R G) q3 (depth U x)) q279
     let q281 := Cash.Proof.pre a 1 q274
     have q282 := @Cash.Proof.cLeaf (Scale.R G) q3 q281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q283 := Cash.Proof.pre b 1 q274
     have q284 := @Cash.Proof.cLeaf (Scale.R G) q3 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q285 := Cash.Proof.both _ _ _ _ _ _ _ q282 q284 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q286 := Cash.Proof.normSub _ _ _ _ _ q273 (Cash.Proof.normNeg _ _ _ q280 q285) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q142 _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q142 _)) (@Cash.Proof.aj _ _ _ _)
       (@Cash.Proof.aj _ _ _ _))
     let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q281
     let q289 := Cash.Proof.pre x 1 q127
     let q290 := Cash.Proof.leaf ⟨0, 1, 0⟩ q289
     have q291 := Cash.Proof.right1 _ _ _ _ _ q213 (@Cash.Proof.azr (Scale.R G) q3 q290)
     let q292 := Cash.Proof.node q288 q163
     have q293 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q163 q288) q291 (@Cash.Proof.aj (Scale.R G) q3 q292 q290)
     let q294 := Cash.Proof.node q142 q227
     let q295 := Cash.Proof.node q292 q290
     have q296 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q227 q142) q293 (@Cash.Proof.aj (Scale.R G) q3 q294 q295)
     let q297 := Cash.Proof.pre x 1 q41
     let q298 := Cash.Proof.leaf ⟨1, 0, 0⟩ q297
     let q299 := Cash.Proof.node q298 q170
     have q300 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q170 q298) (@Cash.Proof.aj (Scale.R G) q3 q162 q299)
     let q301 := Cash.Proof.leaf ⟨0, 1, 0⟩ q283
     let q302 := Cash.Proof.node q301 q234
     have q303 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q3 q234 q301) (@Cash.Proof.aj (Scale.R G) q3 q302 q205)
     let q304 := Cash.Proof.node q162 q299
     let q305 := Cash.Proof.node q302 q205
     have q306 := Cash.Proof.both _ _ _ _ _ _ _ q300 q303 (@Cash.Proof.aj (Scale.R G) q3 q304 q305)
     have q307 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q294 q295) (Cash.Proof.node q304 q305)
     have q309 := @Cash.Proof.cLeaf (Scale.R G) q3 q297 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q310 := @Cash.Proof.cLeaf (Scale.R G) q3 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q311 := Cash.Proof.both _ _ _ _ _ _ _ q310 q192 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q312 := Cash.Proof.both _ _ _ _ _ _ _ q149 q311 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q313 := Cash.Proof.both _ _ _ _ _ _ _ q312 q309 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q314 := Cash.Proof.normSub _ _ _ _ _ q280 (Cash.Proof.normNeg _ _ _ q273 q313) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q166 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q166 _))
       (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     let q315 := Cash.Proof.node q184 q225
     have q316 := Cash.Proof.right0 _ _ _ _ _ q214 (@Cash.Proof.azl (Scale.R G) q3 q315)
     let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ q289
     have q318 := Cash.Proof.left1 _ _ _ _ _ q213 (@Cash.Proof.azr (Scale.R G) q3 q317)
     let q319 := Cash.Proof.leaf ⟨0, 1, 0⟩ q281
     have q320 := Cash.Proof.left1 _ _ _ _ _ q318 (@Cash.Proof.aj (Scale.R G) q3 q319 q317)
     let q321 := Cash.Proof.node q319 q317
     have q322 := Cash.Proof.both _ _ _ _ _ _ _ q316 q320 (@Cash.Proof.aj (Scale.R G) q3 q315 q321)
     let q323 := Cash.Proof.leaf ⟨1, 0, 0⟩ q283
     let q324 := Cash.Proof.node q323 q234
     have q325 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q3 q323 q234) (@Cash.Proof.aj (Scale.R G) q3 q324 q188)
     let q326 := Cash.Proof.leaf ⟨0, 1, 0⟩ q297
     let q327 := Cash.Proof.node q324 q188
     have q328 := Cash.Proof.left1 _ _ _ _ _ q325 (@Cash.Proof.aj (Scale.R G) q3 q326 q327)
     have q329 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node q315 q321) (Cash.Proof.node q326 q327)
     have q330 := Cash.Proof.normSub _ _ _ _ _ q314 (Cash.Proof.normNeg _ _ _ q212 q223) (Cash.Proof.both _ _ _ _ _ _ _ q322 q328 q329)
     have q331 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q330 (f _ ax xb)
     have q332 := @Cash.Proof.cLeaf (Scale.R G) q3 q281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q333 := @Cash.Proof.left0 (Scale.R G) _ q288 q163 q319 Cash.Proof.z q163 q332 (@Cash.Proof.azl (Scale.R G) q3 q163)
     have q334 := @Cash.Proof.both (Scale.R G) _ q292 q290 q319 q317 q163 Cash.Proof.z q163 q333 q310 (@Cash.Proof.azr (Scale.R G) q3 q163)
     have q335 := @Cash.Proof.aLeaf (Scale.R G) q3 q115 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q336 := Cash.Proof.both _ _ _ _ _ _ _ q215 q335 (@Cash.Proof.azl _ _ _)
     let q337 := Cash.Proof.leaf ⟨0, 2, 0⟩ q115
     have q338 := Cash.Proof.left1 _ _ _ _ _ q336 (@Cash.Proof.aj (Scale.R G) q3 q142 q337)
     let q339 := Cash.Proof.node q142 q337
     have q340 := Cash.Proof.both _ _ _ _ _ _ _ q338 q334 (@Cash.Proof.aj (Scale.R G) q3 q339 q163)
     have q341 := @Cash.Proof.left0 (Scale.R G) _ q298 q170 q326 Cash.Proof.z q170 q309 (@Cash.Proof.azl (Scale.R G) q3 q170)
     have q342 := @Cash.Proof.left1 (Scale.R G) _ q162 q299 q326 q170 q171 q341 (@Cash.Proof.aj (Scale.R G) q3 q162 q170)
     have q343 := @Cash.Proof.cLeaf (Scale.R G) q3 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q344 := @Cash.Proof.aLeaf (Scale.R G) q3 q104 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q345 := Cash.Proof.both _ _ _ _ _ _ _ q343 q344 (@Cash.Proof.azl _ _ _)
     let q346 := Cash.Proof.leaf ⟨2, 0, 0⟩ q104
     have q347 := Cash.Proof.both _ _ _ _ _ _ _ q345 q221 (@Cash.Proof.azr (Scale.R G) q3 q346)
     have q348 := Cash.Proof.both _ _ _ _ _ _ _ q342 q347 (@Cash.Proof.aj (Scale.R G) q3 q171 q346)
     have q349 := Cash.Proof.both _ _ _ _ _ _ _ q340 q348 (@Cash.Proof.aj _ _ _ _)
     have q351 := @Cash.Proof.cLeaf (Scale.R G) q3 q115 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q352 := Cash.Proof.both _ _ _ _ _ _ _ q214 q351 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q353 := @Cash.Proof.cLeaf (Scale.R G) q3 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q354 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.node q166 q116) q118 q339 q163 Cash.Proof.z Cash.Proof.z Cash.Proof.z q352 q353 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q355 := @Cash.Proof.cLeaf (Scale.R G) q3 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q356 := @Cash.Proof.both (Scale.R G) _ q106 q121 q162 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q355 q154 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q357 := @Cash.Proof.cLeaf (Scale.R G) q3 q104 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q358 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.node q106 q121) (Cash.Proof.leaf ⟨0, 2, 0⟩ q104) q171 q346 Cash.Proof.z Cash.Proof.z Cash.Proof.z q356 q357 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q359 := Cash.Proof.both _ _ _ _ _ _ _ q354 q358 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q361 := fun (q1 : ¬(b - x) * depth U a + (x - a) * depth U b ≤ (b - a) * depth U x) => have q287 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q286 (@Cash.Proof.negLE _ _ _ _ q1) :);
       have q308 := (Cash.Proof.hadd _ _ _ _ _ q258 q287 (Cash.Proof.both _ _ _ _ _ _ _ q296 q306 q307) :); have q350 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q308 q331 q349 :);
       have q360 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q124 q350 q359 :); (Cash.Proof.hfalse q360 :)
     exact Classical.byContradiction q361)

theorem depth_ratio (U : X.Sub) (s0 : 0 ≤ s) (st : s ≤ t) :
    s * U.depth t ≤ t * U.depth s := by
  simpa only [depth_zero,mul_zero,zero_add,sub_zero] using U.depth_concave le_rfl s0 st

theorem depth_image_le (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    (f.image U).depth t ≤ U.depth t := by
  have := f.leak_image_le U (U.roll t)
  rw [f.image_roll,leak,inf_eq_right.mpr (roll_le_self ..), leak,
    inf_eq_right.mpr (roll_le_self ..)] at this
  exact this

/-- Nakayama, basic form. -/
theorem eq_bot_of_full_roll (nilp : U.roll B = ⊥) (pos : 0 < s)
    (full : U ≤ U.roll s) : U = ⊥ := by
  rcases le_total B s with e|e
  · exact bot_unique (full.trans ((roll_anti U e).trans (le_of_eq nilp)))
  rw [← dim_eq_zero]
  have h := U.depth_ratio pos.le e
  rw [depth, nilp, dim_bot, depth, (roll_le_self ..).antisymm full] at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   let q4 := Cash.Proof.pre (dim U) 1 Cash.Proof.eps
   have q5 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (dim U)) q5
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (dim U)) q6 q5
   have q8 := @Cash.Proof.mzr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q7 q8
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q11 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (dim U)) q10 q11
   have q13 := @Cash.Proof.epsR (Scale.R G) q3 (Cash.Proof.pre s 1 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (dim U) _ _ _ 1 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q12 q14
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (dim U) 1 (Cash.Proof.pre s 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.azl _ _ _)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 h
   have q19 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q10 q19
   have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 pos
   have q23 := @Cash.Proof.azl (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) q6 q23
   have q25 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt (dim U) 0) => Cash.Proof.certify _ _ _ _ q24 q22
   have q27 := fun (q26 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (dim U)) => Cash.Proof.certify _ _ _ _ q12 q26
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (@dim_nonneg G kx C X U)
   have q30 := @Cash.Proof.cLeaf (Scale.R G) q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q32 := fun (q28 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q28 q29 q30)
   have q34 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (dim U) 1 (Cash.Proof.pre s 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q36 := fun (q1 : ¬dim U = 0) => have q33 := (Or.resolve_left (Or.imp q25 q27 (Cash.Proof.neCases _ _ _ q1)) q32 :); have q35 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.hmul _ _ _ _ _ q21 q33 q14) q34 :);
     (Cash.Proof.hfalse q35 :)
   exact Classical.byContradiction q36)

/-- Nakayama modulo another subspace. -/
theorem le_of_full_roll (nilp : U.roll B ≤ V) (pos : 0 < s)
    (full : U ≤ U.roll s ⊔ V) : U ≤ V := by
  rw [← V.proj_ker, ← Hom.preimage_bot, ← Hom.image_le]
  apply le_of_eq (eq_bot_of_full_roll (B:=B) ?_ pos ?_)
  · rw [← Hom.image_roll]
    apply bot_unique
    simpa only [Hom.image_le,Hom.preimage_bot,proj_ker] using nilp
  · rw [← Hom.image_roll, Hom.image_le, Hom.preimage_image, proj_ker, sup_comm]
    exact full

/-- Fill in a bar law from its meaningful interval. -/
theorem free_of_interval (b : 0 ≤ B) (h : ∀ t, 0 ≤ t → t ≤ B →
    (U.roll t).dim = (B - t) * m) : U.Free B m := by
  have e : U.roll B = ⊥ := dim_eq_zero.mp (by rw [h B b le_rfl]; ring)
  refine ⟨b, ?_⟩
  intro t
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht, sub_zero, max_eq_left b, roll_nonpos _ ht]
    simpa using h 0 le_rfl b
  rw [max_eq_left ht]
  rcases le_total t B with g|g
  · rw [max_eq_left (sub_nonneg.mpr g)]; exact h t ht g
  rw [max_eq_right (sub_nonpos.mpr g), bot_unique ((roll_anti U g).trans (le_of_eq e))]
  simp

/-- The chord bound if killed at B. -/
theorem roll_chord (e : U.roll B = ⊥) (dim : U.dim = B * m)
    (t0 : 0 ≤ t) (tb : t ≤ B) :
    (U.roll t).dim ≤ (B - t) * m := by
  rcases (t0.trans tb).eq_or_lt with h|h
  · have : t = B := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Scale.instIsStrictOrderedRingR G
                        let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                        have q5 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q4 q5
                        have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 t0
                        have q9 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q9
                        let q11 := Cash.Proof.pre B 1 Cash.Proof.eps
                        have q12 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q10 q12
                        have q14 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt t B) => Cash.Proof.certify _ _ _ _ q13 q8
                        have q16 := @Cash.Proof.cLeaf (Scale.R G) q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q16
                        have q18 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q17 q18
                        have q20 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt B t) => Cash.Proof.certify _ _ _ _ q19 q15
                        have q22 := @Cash.Proof.cLeaf (Scale.R G) q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q9 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                        have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 tb
                        have q26 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))) => Cash.Proof.hfalse
                          (Cash.Proof.hadd _ _ _ _ _ q21 q24 q23)
                        have q28 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                        have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q4 q28
                        have q30 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 h
                        have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q11) rfl
                        have q32 := @Cash.Proof.azl (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
                        have q35 := fun (q1 : ¬t = B) => have q27 := (Or.resolve_right (Or.imp q14 q20 (Cash.Proof.neCases _ _ _ q1)) q26 :); have q33 := (Cash.Proof.hadd _ _ _ _ _ q27 (Cash.Proof.heqMul _ _ _ q30 q31)
                          (Cash.Proof.left0 _ _ _ _ _ q16 q32) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q33 q9 :); (Cash.Proof.hfalse q34 :)
                        exact Classical.byContradiction q35)
    rw [this,e]; simp
  have g := U.depth_ratio t0 tb
  rw [depth,depth,e,dim_bot] at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   let q4 := Cash.Proof.pre m 1 Cash.Proof.eps
   have q5 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q4)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) (@Cash.Proof.normAtom (Scale.R G) q3 m) q6
   let q8 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.cLeaf (Scale.R G) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) q9
   have q11 := Cash.Proof.normSub _ _ _ _ _ q7 q10 (@Cash.Proof.aj _ _ _ _)
   have q12 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 dim
   have q13 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q4)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q13) rfl
   have q15 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q8)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q17 := Cash.Proof.mulL _ _ _ _ _ _ q14 q16 (@Cash.Proof.aj _ _ _ _)
   have q18 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R G) q3 q4)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q20 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q8)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj _ _ _ _)
   let q23 := Cash.Proof.pre t 1 q4
   let q24 := Cash.Proof.pre B 1 q23
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q26 := Cash.Proof.pre t 1 q8
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   let q28 := Cash.Proof.node q25 q27
   let q29 := Cash.Proof.pre B 2 q4
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   let q31 := Cash.Proof.pre B 1 q8
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q33 := Cash.Proof.node q30 q32
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q17 q22 (@Cash.Proof.ajs (Scale.R G) q3 q28 q33)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q29) rfl
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q31) rfl
   have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj _ _ _ _)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q24) rfl
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q26) rfl
   have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj _ _ _ _)
   have q41 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26))
   have q42 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q12 q34) (Cash.Proof.mulL _ _ _ _ _ _ q37 q40 q41)
   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q44 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q43 q44
   have q46 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 h
   have q47 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim (roll U t))
   have q48 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q48
   have q50 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q49 q50
   have q52 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q4)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q53 q6 (@Cash.Proof.aj _ _ _ _)
   have q55 := Cash.Proof.normMul _ _ _ _ _ q51 (@Cash.Proof.normAtom (Scale.R G) q3 m) q54
   have q56 := @Cash.Proof.cLeaf (Scale.R G) q3 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre B 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q56 q57 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q59 := Cash.Proof.normSub _ _ _ _ _ q47 (Cash.Proof.normNeg _ _ _ q55 q58) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q61 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q23)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
   have q63 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q3 q4)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
   have q65 := @Cash.Proof.epsL (Scale.R G) q3 (Cash.Proof.pre (Sub.dim (roll U t)) 1 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q65) rfl
   let q67 := Cash.Proof.pre B 1 (Cash.Proof.pre (Sub.dim (roll U t)) 1 Cash.Proof.eps)
   have q68 := @Cash.Proof.aj (Scale.R G) q3 q30 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ q62 (Cash.Proof.mulR _ _ _ _ _ _ q64 q66 q68) (@Cash.Proof.ajs _ _ q25 _)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q65) rfl
   have q71 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q8)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
   have q73 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) q32
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) (@Cash.Proof.normNeg _ _ _ _ _ q47 (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
     (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q70 q72 q73)
   have q75 := @Cash.Proof.cLeaf (Scale.R G) q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ t _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) q43 (@Cash.Proof.azr _ _ _))
     (@Cash.Proof.mLeaf _ _ _ q8 q26 _ _ _ (@Cash.Proof.preL _ _ t _ q8 q8 1 (@Cash.Proof.epsL (Scale.R G) q3 q8)) rfl)) q75
   have q77 := Cash.Proof.normSub _ _ _ _ _ q74 q76 (@Cash.Proof.aj _ _ _ q27)
   have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 g
   have q79 := @Cash.Proof.cLeaf (Scale.R G) q3 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) q32 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) Cash.Proof.z q32 q79 (@Cash.Proof.azl (Scale.R G) q3 q32)
   have q81 := Cash.Proof.left1 _ _ _ _ _ q80 (@Cash.Proof.aj (Scale.R G) q3 q30 q32)
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 (@Cash.Proof.aj (Scale.R G) q3 q25 q27) (@Cash.Proof.aj (Scale.R G) q3 q33 q28)
   have q85 := fun (q1 : ¬Sub.dim (roll U t) ≤ (B - t) * m) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (Cash.Proof.negLE _ _ _ q1) :); have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q46 q60 q69) q78 q82 :); have q84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q83 (@Cash.Proof.both _ _ _ _ q33 q28 _ _ _ (@Cash.Proof.both _ _ _ _ q30 q32 _ _ _ (@Cash.Proof.cLeaf _ _ q29 _ _ rfl)
     (@Cash.Proof.cLeaf _ _ q31 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) (@Cash.Proof.both _ _ _ _ q25 q27 _ _ _ (@Cash.Proof.cLeaf _ _ q24 _ _ rfl) q75 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R G) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q84 :)
   exact Classical.byContradiction q85)

/-- It suffices to bound suffix dimensions below. -/
theorem free_of_lower (b : 0 ≤ B) (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (h : ∀ t, 0 ≤ t → t ≤ B → (B - t) * m ≤ (U.roll t).dim) :
    U.Free B m := free_of_interval b fun t ht tb => (roll_chord e dim ht tb).antisymm (h t ht tb)

/-- It even suffices at one interior time. -/
theorem free_of_one (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (s0 : 0 < s) (sb : s < B)
    (h : (B-s)*m ≤ (U.roll s).dim) :
    U.Free B m := by
  have b := s0.trans sb
  have lo (t) (st : s ≤ t) : U.depth t ≤ t*m := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Scale.instIsStrictOrderedRingR G
     let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     have q4 := @Cash.Proof.epsR (Scale.R G) q3 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR m _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) (@Cash.Proof.normAtom (Scale.R G) q3 m) q5
     let q7 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf (Scale.R G) q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) q8
     have q10 := Cash.Proof.normSub _ _ _ _ _ q6 q9 (@Cash.Proof.ajs _ _ _ _)
     have q11 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 dim
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q7) rfl
     let q13 := Cash.Proof.pre m 1 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q13) rfl
     have q15 := Cash.Proof.mulL _ _ _ _ _ _ q12 q14 (@Cash.Proof.aj _ _ _ _)
     have q16 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q7)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q18 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q13)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs _ _ _ _)
     have q21 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q11 q15) q20
     have q22 := @Cash.Proof.epsR (Scale.R G) q3 (Cash.Proof.pre t 1 q13)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q22 rfl
     have q24 := @Cash.Proof.epsR (Scale.R G) q3 (Cash.Proof.pre t 1 q7)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
     have q26 := Cash.Proof.mulL _ _ _ _ _ _ q23 q25 (@Cash.Proof.aj _ _ _ _)
     let q27 := Cash.Proof.pre s 1 Cash.Proof.eps
     have q28 := @Cash.Proof.cLeaf (Scale.R G) q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q28
     have q30 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q29 q30
     have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 st
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q34 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q33 q34
     have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 s0
     have q37 := @Cash.Proof.cLeaf (Scale.R G) q3 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q39 := Cash.Proof.hadd _ _ _ _ _ q32 q36 (Cash.Proof.left1 _ _ _ _ _ q37 q38)
     have q40 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim (roll U s))
     have q41 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q27)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q5 q42 (@Cash.Proof.aj _ _ _ _)
     have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ B s _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q29 (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R G) q3 m) q43
     have q45 := @Cash.Proof.cLeaf (Scale.R G) q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q46 := Cash.Proof.pre m 1 q27
     have q47 := @Cash.Proof.cLeaf (Scale.R G) q3 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q48 := Cash.Proof.both _ _ _ _ _ _ _ q45 q47 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q49 := Cash.Proof.normSub _ _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q44 q48) (@Cash.Proof.aj _ _ _ _)
     have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 h
     have q51 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q13)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
     have q53 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q46)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj _ _ _ _)
     let q56 := Cash.Proof.pre (Sub.dim (roll U s)) 1 Cash.Proof.eps
     have q57 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q56)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
     have q59 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q56)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q13)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q46)))
     have q60 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q39 q50 (Cash.Proof.mulR _ _ _ _ _ _ q58 q55 q59)
     have q61 := @Cash.Proof.epsL (Scale.R G) q3 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q61) rfl
     have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) (@Cash.Proof.normAtom (Scale.R G) q3 m) q62
     let q64 := Cash.Proof.pre t 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
     have q65 := @Cash.Proof.cLeaf (Scale.R G) q3 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q66 := Sub.dim (roll U t)
     have q67 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre q66 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 q66) q67
     let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q66 1 Cash.Proof.eps)
     have q70 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q69
     have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) q68 q70
     have q72 := @Cash.Proof.ajs (Scale.R G) q3 q69 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
     have q73 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) q69)
     have q74 := Cash.Proof.normSub _ _ _ _ _ q71 (Cash.Proof.normNeg _ _ _ q63 q65) (Cash.Proof.left1 _ _ _ _ _ q72 q73)
     have q76 := Cash.Proof.preL (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q27)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
     have q78 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q27)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q78) rfl
     have q80 := Cash.Proof.preL q66 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q27)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
     let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q46)
     let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q66 1 q27)
     have q84 := Cash.Proof.mulL _ _ _ _ _ _ q79 q81 (@Cash.Proof.aj (Scale.R G) q3 q82 q83)
     have q85 := Cash.Proof.mulL _ _ _ _ _ _ q77 q84 (@Cash.Proof.ajs _ _ _ _)
     have q86 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q7)
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
     let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q7)
     let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q56)
     have q91 := Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@Cash.Proof.ajs (Scale.R G) q3 q89 q90)
     have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) (@Cash.Proof.normNeg _ _ _ _ _ q40
       (@Cash.Proof.cLeaf _ _ q56 _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q91
     have q93 := Cash.Proof.preR (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q27)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q95 := Cash.Proof.preR q66 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q3 q27)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     have q97 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 q27)) q83
     have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q71 (Cash.Proof.mulR _ _ _ _ _ _ q94 q96 q97)
     have q99 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (Sub.dim U) 1 q27) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre q66 1 q27) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q99 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q102 := Cash.Proof.normSub _ _ _ _ _ q92 (Cash.Proof.normNeg _ _ _ q98 q101) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q90 q89 _ _ _ (@Cash.Proof.ajs _ _ q89 _) (@Cash.Proof.aj _ _ q90 _)) (@Cash.Proof.aj _ _ _ _))
     have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (@depth_ratio _ kx C qi1 X _ _ U (LT.lt.le s0) st)
     have q104 := @Cash.Proof.left1 (Scale.R G) _ q82 q83 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q66 1 q27)) Cash.Proof.z q82 q100 (@Cash.Proof.azr (Scale.R G) q3 q82)
     have q105 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 q27)) q89 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim U) 1 q27)) Cash.Proof.z q89 q99 (@Cash.Proof.azl (Scale.R G) q3 q89)
     have q106 := Cash.Proof.right1 _ _ _ _ _ q105 (@Cash.Proof.aj (Scale.R G) q3 q90 q89)
     have q107 := @Cash.Proof.aj (Scale.R G) q3 q82 (Cash.Proof.node q90 q89)
     have q111 := fun (q1 : ¬depth U t ≤ t * m) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q74 (Cash.Proof.negLE _ _ _ q1) :); have q108 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q75 q36 q85) q103 (Cash.Proof.both _ _ _ _ _ _ _ q104 q106 q107) :); have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q60 q108 (@Cash.Proof.both _ _ _ _ q82 _ _ q89 _
       (@Cash.Proof.left1 _ _ _ _ q82 _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.right0 _ _ q90 q89 _ _ q89 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Scale.R G) q3 q89))
       (@Cash.Proof.aj _ _ _ q89)) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q21 q26) q109 (@Cash.Proof.both _ _ _ _ _ q89 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
       (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q110 :)
     exact Classical.byContradiction q111)
  apply free_of_lower b.le dim e
  intro t ht tb
  rcases le_total s t with st|ts
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Scale.instIsStrictOrderedRingR G
     let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
     let q4 := Cash.Proof.pre m 1 Cash.Proof.eps
     have q5 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q4)
     have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
     have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) (@Cash.Proof.normAtom (Scale.R G) q3 m) q6
     let q8 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.cLeaf (Scale.R G) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) q9
     have q11 := Cash.Proof.normSub _ _ _ _ _ q7 q10 (@Cash.Proof.aj _ _ _ _)
     have q12 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 dim
     have q13 := @Cash.Proof.epsR (Scale.R G) q3 (Cash.Proof.pre B 1 q4)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q3 q8) rfl
     have q16 := Cash.Proof.mulL _ _ _ _ _ _ q14 q15 (@Cash.Proof.aj _ _ _ _)
     have q17 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim (roll U t))
     let q18 := Cash.Proof.pre (Sub.dim (roll U t)) 1 Cash.Proof.eps
     have q19 := @Cash.Proof.cLeaf (Scale.R G) q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (Sub.dim U)) (Cash.Proof.normNeg _ _ _ q17 q19) q20
     have q22 := @Cash.Proof.cLeaf (Scale.R G) q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q9 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
     have q24 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q4)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) (@Cash.Proof.normAtom (Scale.R G) q3 m) q25
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     have q28 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q4)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q27)
     have q29 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q21 q23) q28
     have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (lo _ st)
     have q31 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 t) q31
     have q33 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q32 q33
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
     have q36 := Cash.Proof.mulL _ _ _ _ _ _ q35 q6 (@Cash.Proof.ajs _ _ _ _)
     have q37 := Cash.Proof.normMul _ _ _ _ _ q34 (@Cash.Proof.normAtom (Scale.R G) q3 m) q36
     have q38 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg _ _ _ q17 q19) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     have q40 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre t 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := Cash.Proof.both _ _ _ _ _ _ _ q40 (@Cash.Proof.left0 _ _ _ q27 _ _ q27 q19 (@Cash.Proof.azl _ _ q27)) (@Cash.Proof.azl (Scale.R G) q3 q27)
     have q42 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q4)) q27
     have q45 := fun (q1 : ¬(B - t) * m ≤ Sub.dim (roll U t)) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (Cash.Proof.negLE _ _ _ q1) :); have q43 := (Cash.Proof.hadd _ _ _ _ _ q30 q39
       (Cash.Proof.right1 _ _ _ _ _ q41 q42) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q12 q16) q43 (@Cash.Proof.both _ _ _ _ _ q27 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q9 (@Cash.Proof.azl
       (Scale.R G) q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
     exact Classical.byContradiction q45)
  have g := U.depth_concave ht ts sb.le
  have dB : U.depth B = B*m := by simp [depth,dim,e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Sub.dim (roll U t)
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   let q5 := Cash.Proof.pre m 1 Cash.Proof.eps
   have q6 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q5)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normAtom (Scale.R G) q4 m) q7
   have q9 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (roll U B))
   let q10 := Cash.Proof.pre (Sub.dim (roll U B)) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Scale.R G) q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q12 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.ajs (Scale.R G) q4 q13 q14)
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf (Scale.R G) q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q19 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q15 q18) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q20 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 dB
   have q21 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q8 (@Cash.Proof.normNeg _ _ _ q13 _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) q17) (@Cash.Proof.aj _ _ _ _)) dim
   have q22 := @Cash.Proof.epsR (Scale.R G) q4 (Cash.Proof.pre B 1 q5)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q12) rfl
   have q25 := Cash.Proof.mulL _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj _ _ _ q13)
   have q26 := Cash.Proof.hadd _ _ _ _ _ q20 (Cash.Proof.heqMul _ _ _ q21 q25) (@Cash.Proof.both _ _ _ _ _ q13 _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
     (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) (@Cash.Proof.azr _ _ _))
   have q27 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q10)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.preR s _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q10)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
   let q31 := Cash.Proof.pre t 1 q10
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q33 := Cash.Proof.pre s 1 q10
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q35 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.ajs (Scale.R G) q4 q32 q34)
   have q36 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q10)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
   let q38 := Cash.Proof.pre B 1 q10
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q40 := Cash.Proof.mulR _ _ _ _ _ _ q28 q37 (@Cash.Proof.aj (Scale.R G) q4 q32 q39)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q31) (@Eq.refl Bool true)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q38) (@Eq.refl Bool true)
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q45 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj (Scale.R G) q4 q43 q44)
   have q46 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q26 q40) q45
   have q47 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 t) q47
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)
   let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q48 (@Cash.Proof.ajs (Scale.R G) q4 q49 q50)
   have q52 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q5)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q53 q7 (@Cash.Proof.ajs _ _ _ _)
   have q55 := Cash.Proof.normMul _ _ _ _ _ q51 (@Cash.Proof.normAtom (Scale.R G) q4 m) q54
   have q56 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q2) q56
   let q58 := Cash.Proof.pre t 1 q5
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q60 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q59
   have q61 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 q5)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q59)
   have q62 := Cash.Proof.normSub _ _ _ _ _ q55 q57 (Cash.Proof.left1 _ _ _ _ _ q60 q61)
   let q64 := Cash.Proof.pre s 1 Cash.Proof.eps
   have q65 := @Cash.Proof.cLeaf (Scale.R G) q4 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 s) q65
   have q67 := @Cash.Proof.aj (Scale.R G) q4 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
   have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q66 q67
   have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 sb
   have q70 := Cash.Proof.preB B _ _ _ 1 1 (@Cash.Proof.epsR (Scale.R G) q4 q5)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q72 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q58)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q74 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre B 1 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q74) rfl
   let q76 := Cash.Proof.pre B 1 q58
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q78 := Cash.Proof.pre q2 1 (Cash.Proof.pre B 1 Cash.Proof.eps)
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
   have q80 := Cash.Proof.mulL _ _ _ _ _ _ q73 q75 (@Cash.Proof.aj (Scale.R G) q4 q77 q79)
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q71 q80 (@Cash.Proof.ajs _ _ _ _)
   have q82 := Cash.Proof.preL m _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q64)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL B _ _ _ 1 q82) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q82) rfl
   have q85 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q64)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   let q87 := Cash.Proof.pre m 1 q64
   let q88 := Cash.Proof.pre t 1 q87
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   let q90 := Cash.Proof.pre q2 1 q64
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q92 := Cash.Proof.mulL _ _ _ _ _ _ q84 q86 (@Cash.Proof.ajs (Scale.R G) q4 q89 q91)
   let q93 := Cash.Proof.pre B 1 q87
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
   let q95 := Cash.Proof.node q91 q89
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q83 q92 (@Cash.Proof.aj (Scale.R G) q4 q94 q95)
   have q97 := Cash.Proof.mulR _ _ _ _ _ _ q81 q96 (@Cash.Proof.ajs _ _ _ _)
   let q98 := Cash.Proof.node q43 q77
   have q99 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q43 q77) (@Cash.Proof.aj (Scale.R G) q4 q98 q79)
   let q100 := Cash.Proof.pre B 2 q5
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   let q102 := Cash.Proof.node q98 q79
   let q103 := Cash.Proof.node q101 q44
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ q99 (@Cash.Proof.ajs (Scale.R G) q4 q44 q101) (@Cash.Proof.aj (Scale.R G) q4 q102 q103)
   have q105 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q94 q95) (Cash.Proof.node q102 q103)
   have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ s t _ q50 _ (@Cash.Proof.normAtom (Scale.R G) q4 s) q48 (@Cash.Proof.ajs _ _ _ q50)) ts
   have q108 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q50 q49) q65 (@Cash.Proof.azr _ _ _)
   have q109 := Cash.Proof.preR m _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q64)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 s) (@Cash.Proof.normAtom (Scale.R G) q4 m) q110
   have q112 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (roll U s))
   let q113 := Cash.Proof.pre (Sub.dim (roll U s)) 1 Cash.Proof.eps
   have q114 := @Cash.Proof.cLeaf (Scale.R G) q4 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.ajs (Scale.R G) q4 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q113)
   have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) (Cash.Proof.normNeg _ _ _ q112 q114) q115
   have q117 := @Cash.Proof.cLeaf (Scale.R G) q4 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q117 q17 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q119 := Cash.Proof.normSub _ _ _ _ _ q111 (Cash.Proof.normNeg _ _ _ q116 q118) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q120 := @le_rfl (Scale.R G) instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder s
   have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q119 (lo _ q120)
   have q122 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q87)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   have q124 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q113)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q124 rfl
   let q126 := Cash.Proof.pre t 1 q113
   let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q129 := Cash.Proof.mulR _ _ _ _ _ _ q125 q123 (@Cash.Proof.ajs (Scale.R G) q4 q127 q128)
   have q130 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q87)
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q113)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   let q134 := Cash.Proof.pre B 1 q113
   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   have q137 := Cash.Proof.mulR _ _ _ _ _ _ q133 q131 (@Cash.Proof.ajs (Scale.R G) q4 q135 q136)
   let q138 := Cash.Proof.node q128 q127
   have q139 := @Cash.Proof.ajs (Scale.R G) q4 q138 (Cash.Proof.node q136 q135)
   have q140 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q12)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q140 rfl
   have q142 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q12)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q142 rfl
   have q144 := Cash.Proof.mulL _ _ _ _ _ _ q141 q143 (@Cash.Proof.ajs _ _ _ _)
   have q145 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q129 q137 q139) q144 (@Cash.Proof.aj _ _ _ _)
   have q146 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q107 q69 q108) q121 q145
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q132 rfl
   let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
   let q150 := Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.ajs (Scale.R G) q4 q149 q150)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q140 rfl
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
   have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.ajs _ _ _ _)
   let q155 := Cash.Proof.pre B 1 q12
   let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
   let q157 := Cash.Proof.pre t 1 q12
   let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q157
   have q159 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q150 q149) (Cash.Proof.node q156 q158)
   have q160 := Cash.Proof.normMul _ _ _ _ _ q51 q116 (Cash.Proof.mulR _ _ _ _ _ _ q151 q154 q159)
   have q161 := @Cash.Proof.epsR (Scale.R G) q4 (Cash.Proof.pre B 1 Cash.Proof.eps)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q161) rfl
   let q163 := Cash.Proof.node q156 q79
   have q164 := @Cash.Proof.mulR (Scale.R G) _ q59 q13 q49 q79 q156 q163 q162 q153 (@Cash.Proof.ajs (Scale.R G) q4 q79 q156)
   have q165 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q64)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := Cash.Proof.preR (Sub.dim U) _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q64)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q167 rfl
   let q169 := Cash.Proof.pre (Sub.dim U) 1 q64
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   have q171 := Cash.Proof.mulR _ _ _ _ _ _ q166 q168 (@Cash.Proof.ajs (Scale.R G) q4 q91 q170)
   let q172 := Cash.Proof.node q170 q91
   have q173 := Cash.Proof.mulL _ _ _ _ _ _ q164 q171 (@Cash.Proof.ajs (Scale.R G) q4 q163 q172)
   have q174 := Cash.Proof.normMul _ _ _ _ _ q68 (@Cash.Proof.normSub _ _ _ q2 q13 q59 _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) q57 (@Cash.Proof.ajs _ _ q13 q59)) q173
   have q175 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q10)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q175 rfl
   let q177 := Cash.Proof.node q32 q158
   have q178 := @Cash.Proof.mulR (Scale.R G) _ q14 q13 q50 q32 q158 q177 q176 q152 (@Cash.Proof.aj (Scale.R G) q4 q32 q158)
   have q179 := Cash.Proof.preL s _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q10)
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q179 rfl
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
   let q182 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   have q183 := Cash.Proof.mulR _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj (Scale.R G) q4 q34 q182)
   have q184 := @Cash.Proof.ajs (Scale.R G) q4 q177 (Cash.Proof.node q34 q182)
   have q185 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ s t _ q50 _ (@Cash.Proof.normAtom (Scale.R G) q4 s) q48 (@Cash.Proof.ajs _ _ _ q50)) q15 (Cash.Proof.mulL _ _ _ _ _ _ q178 q183 q184)
   have q186 := @Cash.Proof.cLeaf (Scale.R G) q4 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.left0 (Scale.R G) _ q170 q91 q182 Cash.Proof.z q91 q186 (@Cash.Proof.azl (Scale.R G) q4 q91)
   let q188 := Cash.Proof.node q34 q91
   have q189 := @Cash.Proof.right1 (Scale.R G) _ q34 q182 q172 q91 q188 q187 (@Cash.Proof.aj (Scale.R G) q4 q34 q91)
   let q190 := Cash.Proof.node q32 q163
   have q191 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q163 q32) (@Cash.Proof.aj (Scale.R G) q4 q190 q158)
   have q192 := @Cash.Proof.aj (Scale.R G) q4 q188 (Cash.Proof.node q190 q158)
   have q193 := Cash.Proof.normAdd _ _ _ _ _ q174 q185 (Cash.Proof.both _ _ _ _ _ _ _ q189 q191 q192)
   have q194 := @Cash.Proof.cLeaf (Scale.R G) q4 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := @Cash.Proof.cLeaf (Scale.R G) q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q196 := @Cash.Proof.cLeaf (Scale.R G) q4 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.cLeaf (Scale.R G) q4 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q198 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
   let q199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
   have q200 := @Cash.Proof.both (Scale.R G) _ q156 q79 q198 q199 Cash.Proof.z Cash.Proof.z Cash.Proof.z q196 q197 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q201 := Cash.Proof.both _ _ _ _ _ _ _ q195 q200 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q201 q194 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q203 := @Cash.Proof.cLeaf (Scale.R G) q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q204 := @Cash.Proof.cLeaf (Scale.R G) q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q206 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
   have q207 := @Cash.Proof.both (Scale.R G) _ q34 q91 q205 q206 Cash.Proof.z Cash.Proof.z Cash.Proof.z q203 q204 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q208 := Cash.Proof.both _ _ _ _ _ _ _ q207 q202 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q209 := Cash.Proof.normNeg ((B - s) * depth U t + (s - t) * depth U B) _ _ q193 q208
   have q210 := @Cash.Proof.right0 (Scale.R G) _ q198 q199 q156 Cash.Proof.z q199 q196 (@Cash.Proof.azl (Scale.R G) q4 q199)
   let q211 := Cash.Proof.node q198 q199
   let q212 := Cash.Proof.node q43 q199
   have q213 := @Cash.Proof.right1 (Scale.R G) _ q43 q211 q156 q199 q212 q210 (@Cash.Proof.aj (Scale.R G) q4 q43 q199)
   have q214 := Cash.Proof.both _ _ _ _ _ _ _ q213 q194 (@Cash.Proof.azr (Scale.R G) q4 q212)
   let q215 := Cash.Proof.node q205 q150
   let q216 := Cash.Proof.node q206 q149
   have q217 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q150 q205) (@Cash.Proof.ajs (Scale.R G) q4 q149 q206) (@Cash.Proof.aj (Scale.R G) q4 q215 q216)
   have q218 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q215 q216) q212
   have q219 := Cash.Proof.normSub _ _ _ _ _ q160 q209 (Cash.Proof.both _ _ _ _ _ _ _ q217 q214 q218)
   have q220 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q219 g
   have q221 := @Cash.Proof.cLeaf (Scale.R G) q4 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.right1 (Scale.R G) _ q205 q150 q135 Cash.Proof.z q205 q221 (@Cash.Proof.azr (Scale.R G) q4 q205)
   let q223 := Cash.Proof.node q136 q205
   have q224 := @Cash.Proof.left1 (Scale.R G) _ q136 q135 q215 q205 q223 q222 (@Cash.Proof.aj (Scale.R G) q4 q136 q205)
   have q225 := @Cash.Proof.cLeaf (Scale.R G) q4 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := @Cash.Proof.left1 (Scale.R G) _ q128 q127 q149 Cash.Proof.z q128 q225 (@Cash.Proof.azr (Scale.R G) q4 q128)
   let q227 := Cash.Proof.node q206 q128
   have q228 := @Cash.Proof.right1 (Scale.R G) _ q206 q149 q138 q128 q227 q226 (@Cash.Proof.aj (Scale.R G) q4 q206 q128)
   have q229 := Cash.Proof.both _ _ _ _ _ _ _ q224 q228 (@Cash.Proof.aj (Scale.R G) q4 q223 q227)
   let q230 := Cash.Proof.node q43 q211
   have q231 := @Cash.Proof.right1 (Scale.R G) _ q43 q199 q198 q211 q230 (@Cash.Proof.aj (Scale.R G) q4 q198 q199) (@Cash.Proof.aj (Scale.R G) q4 q43 q211)
   let q232 := Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q233 := Cash.Proof.left0 _ _ _ _ _ q231 (@Cash.Proof.aj (Scale.R G) q4 q230 q232)
   have q234 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q223 q227) (Cash.Proof.node q230 q232)
   have q235 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q146 q220 (Cash.Proof.both _ _ _ _ _ _ _ q229 q233 q234)
   have q236 := @Cash.Proof.cLeaf (Scale.R G) q4 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q237 := @Cash.Proof.right0 (Scale.R G) _ q136 q205 q94 Cash.Proof.z q205 q236 (@Cash.Proof.azl (Scale.R G) q4 q205)
   have q238 := @Cash.Proof.cLeaf (Scale.R G) q4 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q239 := Cash.Proof.both _ _ _ _ _ _ _ q204 q238 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q240 := @Cash.Proof.both (Scale.R G) _ q94 q95 q223 q227 q205 Cash.Proof.z q205 q237 q239 (@Cash.Proof.azr (Scale.R G) q4 q205)
   have q241 := @Cash.Proof.right1 (Scale.R G) _ q198 q199 q79 Cash.Proof.z q198 q197 (@Cash.Proof.azr (Scale.R G) q4 q198)
   have q242 := @Cash.Proof.aLeaf (Scale.R G) q4 q31 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q243 := Cash.Proof.leaf ⟨0, 2, 0⟩ q31
   have q244 := Cash.Proof.left0 _ _ _ _ _ q242 (@Cash.Proof.aj (Scale.R G) q4 q243 q77)
   let q245 := Cash.Proof.node q243 q77
   have q246 := Cash.Proof.both _ _ _ _ _ _ _ q244 q241 (@Cash.Proof.aj (Scale.R G) q4 q245 q198)
   let q247 := Cash.Proof.node q232 q101
   have q248 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q101 q232) (@Cash.Proof.aj (Scale.R G) q4 q247 q44)
   let q249 := Cash.Proof.node q245 q198
   let q250 := Cash.Proof.node q247 q44
   have q251 := Cash.Proof.both _ _ _ _ _ _ _ q246 q248 (@Cash.Proof.aj (Scale.R G) q4 q249 q250)
   let q252 := Cash.Proof.node q249 q250
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q240 q251 (@Cash.Proof.aj (Scale.R G) q4 q205 q252)
   have q255 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q5)
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q255) rfl
   have q257 := Cash.Proof.mulL _ _ _ _ _ _ q28 q256 (@Cash.Proof.aj _ _ q32 _)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
   have q259 := Cash.Proof.mulL _ _ _ _ _ _ q37 q258 (@Cash.Proof.ajs _ _ q39 _)
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   let q261 := Cash.Proof.node q32 q260
   let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q100
   have q263 := @Cash.Proof.aj (Scale.R G) q4 q261 (Cash.Proof.node q262 q39)
   have q264 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q12)
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q264 rfl
   have q266 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q4 q12)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q266 rfl
   have q268 := Cash.Proof.mulR _ _ _ _ _ _ q265 q267 (@Cash.Proof.ajs (Scale.R G) q4 q158 q156)
   let q269 := Cash.Proof.node q158 q262
   have q270 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q262 q158) (@Cash.Proof.aj (Scale.R G) q4 q269 q39)
   let q271 := Cash.Proof.node q261 q156
   let q272 := Cash.Proof.node q269 q39
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q4 q261 q156) q270 (@Cash.Proof.aj (Scale.R G) q4 q271 q272)
   have q274 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q257 q259 q263) q268 q273
   have q275 := @Cash.Proof.aLeaf (Scale.R G) q4 q31 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q276 := @Cash.Proof.cLeaf (Scale.R G) q4 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q277 := @Cash.Proof.both (Scale.R G) _ q243 q77 q32 q260 q43 Cash.Proof.z q43 q275 q276 (@Cash.Proof.azr (Scale.R G) q4 q43)
   have q278 := @Cash.Proof.cLeaf (Scale.R G) q4 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q279 := @Cash.Proof.both (Scale.R G) _ q245 q198 q261 q156 q43 Cash.Proof.z q43 q277 q278 (@Cash.Proof.azr (Scale.R G) q4 q43)
   have q280 := @Cash.Proof.cLeaf (Scale.R G) q4 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q281 := @Cash.Proof.cLeaf (Scale.R G) q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q282 := Cash.Proof.both _ _ _ _ _ _ _ q280 q281 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q283 := @Cash.Proof.cLeaf (Scale.R G) q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q284 := @Cash.Proof.both (Scale.R G) _ q247 q44 q269 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q282 q283 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q285 := @Cash.Proof.both (Scale.R G) _ q249 q250 q271 q272 q43 Cash.Proof.z q43 q279 q284 (@Cash.Proof.azr (Scale.R G) q4 q43)
   have q286 := @Cash.Proof.left1 (Scale.R G) _ q205 q252 (Cash.Proof.node q271 q272) q43 (Cash.Proof.node q205 q43) q285 (@Cash.Proof.aj (Scale.R G) q4 q205 q43)
   have q288 := Cash.Proof.both _ _ _ _ _ _ _ q203 q195 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q290 := fun (q1 : ¬(B - t) * m ≤ q2) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.negLE _ _ _ q1) :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46
     (Cash.Proof.hmul _ _ _ _ _ q63 q69 q97) (Cash.Proof.right1 _ _ _ _ _ q104 q105) :); have q254 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q106 q235 q253 :);
     have q287 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q254 (Cash.Proof.heqMul _ _ _ q20 q274) q286 :); have q289 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q26 q35) q287 q288 :);
     (Cash.Proof.hfalse q289 :)
   exact Classical.byContradiction q290)

/-- Criterion via finding one suffix containing the corresponding kernel piece. -/
theorem free_of_ker (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (s0 : 0 < s) (sb : s < B)
    (h : U ⊓ X.rollKer s ≤ U.roll (B-s)) :
    U.Free B m := by
  have n : B-s < B := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Scale.instIsStrictOrderedRingR G
                          let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                          have q4 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q4
                          have q6 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ B s _ _ _ (@Cash.Proof.normAtom _ _ B) (@Cash.Proof.normNeg _ _ s _ _ (@Cash.Proof.normAtom _ _ s) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                            (@Cash.Proof.ajs _ _ _ _)) q5 (Cash.Proof.left1 _ _ _ _ _ q4 q6)
                          have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                          have q10 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q9 q10
                          have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 s0
                          have q13 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q15 := fun (q1 : ¬B - s < B) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q12 q13) :)
                          exact Classical.byContradiction q15)
  have p : 0 < B-s := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Scale.instIsStrictOrderedRingR G
                          let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                          have q4 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q5 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q6 := Cash.Proof.both _ _ _ _ _ _ _ q4 q5 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ B s _ _ _ (@Cash.Proof.normAtom _ _ B) (@Cash.Proof.normNeg _ _ s _ _ (@Cash.Proof.normAtom _ _ s) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                            (@Cash.Proof.ajs _ _ _ _)) q6
                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) q7 (@Cash.Proof.azl _ _ _)
                          have q10 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 s) q10
                          have q12 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 B) q11 q12
                          have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 sb
                          have q15 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q16 := Cash.Proof.both _ _ _ _ _ _ _ q10 q15 (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
                          have q18 := fun (q1 : ¬0 < B - s) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q9 q14 q16) :)
                          exact Classical.byContradiction q18)
  apply free_of_one dim e s0 sb
  rw [dim_roll]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Sub.dim (U ⊓ rollKer X s)
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
   have q5 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre B 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q6 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ B s _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normNeg _ _ s _ _ (@Cash.Proof.normAtom _ _ s) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q7
   have q9 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q8 (Cash.Proof.right0 _ _ _ _ _ q5 q9)
   have q11 := @Cash.Proof.epsL (Scale.R G) q4 (Cash.Proof.pre m 1 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s _ _ _ 1 q11) rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom (Scale.R G) q4 m) q12
   have q14 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (roll U (B - s)))
   let q15 := Cash.Proof.pre (Sub.dim (roll U (B - s))) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 (Cash.Proof.pre m 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q18 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q14 q16) q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (roll_chord e dim (LT.lt.le p) (LT.lt.le n))
   let q20 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf (Scale.R G) q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q2) q21
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q24 := @Cash.Proof.aj (Scale.R G) q4 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q22 q24) (dim_mono h)
   let q26 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf (Scale.R G) q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) q27
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL B _ _ _ 1 q11) rfl
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) (@Cash.Proof.normAtom (Scale.R G) q4 m) q29
   let q31 := Cash.Proof.pre B 1 (Cash.Proof.pre m 1 Cash.Proof.eps)
   have q32 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q33 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q28 q32) dim
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q31) rfl
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q4 q26) rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj _ _ _ _)
   have q37 := Cash.Proof.hadd _ _ _ _ _ q25 (Cash.Proof.heqMul _ _ _ q33 q36) (@Cash.Proof.aj _ _ _ _)
   have q38 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 s) q38
   have q40 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 B) q39 q40
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL s _ _ _ 1 q11) rfl
   have q43 := Cash.Proof.mulL _ _ _ _ _ _ q29 q42 (@Cash.Proof.ajs _ _ _ _)
   have q44 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom (Scale.R G) q4 m) q43
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim U)) q22 (@Cash.Proof.ajs _ _ _ _)
   have q46 := @Cash.Proof.cLeaf (Scale.R G) q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q48 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q27 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 (Cash.Proof.pre m 1 Cash.Proof.eps))
   have q50 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node q47 q49) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26))
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q49 q47) q32 q50
   have q52 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q45 q48) q51
   have q54 := @Cash.Proof.right0 (Scale.R G) _ q47 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) Cash.Proof.z q49 q46 (@Cash.Proof.azl (Scale.R G) q4 q49)
   have q55 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.aj (Scale.R G) q4 q23 q49)
   have q56 := @Cash.Proof.cLeaf (Scale.R G) q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q56 q27 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
   have q58 := @Cash.Proof.azr (Scale.R G) q4 (Cash.Proof.node q23 q49)
   have q61 := fun (q1 : ¬(B - s) * m ≤ Sub.dim U - q2) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 (@Cash.Proof.negLE _ _ _ _ q1) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q37 q53
     (Cash.Proof.both _ _ _ _ _ _ _ q55 q57 q58) :); have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q59 (@Cash.Proof.both _ _ _ _ q23 q49 _ _ _ (@Cash.Proof.cLeaf _ _ q15 _ _ rfl) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
     (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
   exact Classical.byContradiction q61)

end Obj.Sub

namespace Obj

variable {s t : G.R}

theorem depth_mono (X : C.Obj) (e : s ≤ t) : X.depth s ≤ X.depth t :=
  Sub.depth_mono_time ⊤ e

theorem depth_nonneg (X : C.Obj) (t : G.R) : 0 ≤ X.depth t := Sub.depth_nonneg ⊤ _

theorem depth_le (X : C.Obj) (t : G.R) : X.depth t ≤ X.dim := Sub.depth_le ⊤ _

theorem depth_zero (X : C.Obj) : X.depth 0 = 0 := Sub.depth_zero ⊤

theorem depth_concave (X : C.Obj) {a b x : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (xb : x ≤ b) :
    (b-x)*X.depth a + (x-a)*X.depth b ≤ (b-a)*X.depth x :=
  Sub.depth_concave ⊤ a0 ax xb

theorem depth_ratio (X : C.Obj) (s0 : 0 ≤ s) (st : s ≤ t) :
    s * X.depth t ≤ t * X.depth s := Sub.depth_ratio ⊤ s0 st

end Obj
end OAI.NumberTheory.RankCircuits.HX
