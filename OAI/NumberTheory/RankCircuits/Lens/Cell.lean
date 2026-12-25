-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Slot

/-- Radial subinterval in the slot, possibly empty. -/
def Cell (s : Slot) (l r : ℝˢ) : Prop := s.a ≤ l ∧ l ≤ r ∧ r ≤ s.b

def clip (s : Slot) (x : ℝˢ) : ℝˢ := min s.b (max s.a x)

/-- Length on a radial interval. Arguments clipped. Signed if reversed. -/
def muOn (s : Slot) (l r : ℝˢ) : ℝˢ :=
  s.t * (hlog (s.clip r) - hlog (s.clip l))

/-- Horizontal length on a radial interval. Arguments clipped. Signed if reversed. -/
def nuOn (s : Slot) (l r : ℝˢ) : ℝˢ :=
  s.t * ((s.clip l)⁻¹ - (s.clip r)⁻¹)

theorem full (s : Slot) : s.Cell s.a s.b := ⟨le_rfl,s.lt.le,le_rfl⟩

theorem clip_bounds (s : Slot) (x : ℝˢ) : s.a ≤ s.clip x ∧ s.clip x ≤ s.b :=
  by unfold clip; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := max (a s) x
                   let q3 := min (b s) q2
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := HB.a (I s)
                   let q7 := Tropic.Op.sub q5 q6 q3
                   let q8 := HB.b (I s)
                   let q9 := Tropic.Op.sub q5 q3 q8
                   let q10 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 q6) fun h => q6) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h =>
                                                      Tropic.Op.sub q5 q2 q3) fun h => q3))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q7) fun h => Tropic.Op.sub q5 q8 q3) (Tropic.fork q5 7 (fun h => q8) (Tropic.fork q5 8 (fun h =>
                     Tropic.Op.sub q5 q8 q6) fun h => q9))) }
                   have q11 := Tropic.spot_intro q5 q10 3 (Tropic.Op.sub q5 q2 q3) 13 rfl rfl
                   have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q5 q10 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 q3)
                   have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 0 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 1 q6 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 2 q2 13 rfl rfl)
                     (@Tropic.Op.subRow q5 q2 q6))
                   have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
                   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 8 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 1 q6 13 rfl rfl) q8 _
                     (@Tropic.spot_intro q5 q10 7 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 q6)))
                   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 6 _ 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q10 4 q3 13 rfl rfl) q8 _ (@Tropic.spot_intro q5 q10 7 q8 13 rfl rfl)
                     (@Tropic.Op.subRow q5 q8 q3)) _ q18
                   have q22 := fun (q20 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q8 q6)) => Iff.mp (Tropic.Op.ltNot q5 q6 q8) (HB.lt (I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q6) (@Tropic.Step.sign_cover q5 _ q20))
                   have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q10 8 _ 13 rfl rfl) (Classical.byContradiction q22)
                   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 6 _ 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q10 4 q3 13 rfl rfl) q8 _
                     (@Tropic.spot_intro q5 q10 7 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 q3))) _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q9 _ (Tropic.spot_intro q5 q10 9 q9 13 rfl rfl) q8 _
                     (@Tropic.spot_intro q5 q10 7 q8 13 rfl rfl) q3 _ (Tropic.spot_intro q5 q10 4 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 q8)))
                   have q30 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q10 6 _ 13 rfl rfl) (Tropic.Op.minX q5 q8 q2)
                   have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q29) (Tropic.Pack.spot (Nat.pow 13 6)) q30
                   have q33 := fun (q28 : ¬Tropic.Good q5 true true q9) => Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.spot_intro q5 q10 9 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 6))) q31 0
                     (@Tropic.checked q5 q10 _ 13 rfl rfl) q28
                   have q34 := @Iff.mpr _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 q3 q8) (Classical.byContradiction q33)
                   have q44 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q10 0 _ 13 rfl rfl) (Tropic.Op.maxX q5 q6 x)
                   have q47 := fun (q1 : ¬(a s ≤ q3 ∧ q3 ≤ b s)) => have q36 := (fun (q27 : Tropic.Good q5 true true q7) => have q35 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q3) q27) q34 :); (q1 q35 :) :); have q38 := (fun
                     (q17 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 (Tropic.Op.sub q5 q8 q3)) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q10 6 _ 13 rfl rfl) q17 :); have q25 := (Tropic.Lin.plus _ _ _ _
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q24 (Tropic.Pack.spot (Nat.pow 13 8)) q23 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q19) _ q25 :);
                     (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q10 5 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                     (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 1)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q26 0 (@Tropic.checked q5 q10 _ 13 rfl rfl) q36 :) :);
                     have q41 := (fun (q39 : Tropic.Good q5 false false q7) => have q40 := (@Iff.mpr _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 q6 q3) (Tropic.Step.of_zero _ _ true q39) :); (q1 (And.intro q40 q34) :) :);
                     have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 :); have q43 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q5 q8 q2 q42) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                     (Nat.pow 13 0)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q43) :);
                     (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                        (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q45) 0
                        (@Tropic.checked q5 q10 _ 13 rfl rfl) q36 :)
                   exact Classical.byContradiction q47)

variable {s : Slot} {l m r : ℝˢ}

theorem clip_fix (h : s.a ≤ l) (e : l ≤ s.b) : s.clip l = l := by unfold clip; (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := fixed ℝ
                                                                                let q3 := max (a s) l
                                                                                let q4 := min (b s) q3
                                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                                                                let q8 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                                have q9 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q9
                                                                                let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps)
                                                                                let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                                have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 l) q10 (@Cash.Proof.aj (Obj.El q2) q7 q11 q12)
                                                                                have q14 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 l) => @Cash.Proof.certify _ q7 _ _ _ _ q13 q5
                                                                                have q16 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre l 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 l) q16
                                                                                have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q17 (@Cash.Proof.ajs _ _ _ _)
                                                                                have q19 := fun (q15 : Cash.Proof.cmp Cash.Proof.Kind.gt l q4) => Cash.Proof.certify _ _ _ _ q18 q15
                                                                                have q21 := And.right (@Cash.Rules.max_rule (Obj.El q2) q7 (a s) l)
                                                                                have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 l _ _ _ (@Cash.Proof.normAtom _ _ q3) q17 (@Cash.Proof.ajs _ _ _ _))
                                                                                  (And.left q21)
                                                                                have q25 := fun (q23 : min (b s) q3 = b s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q4 _ q12 _ (@Cash.Proof.normAtom _ _ _) q10
                                                                                  (@Cash.Proof.aj _ _ _ q12)) q23
                                                                                have q28 := fun (q26 : min (b s) q3 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q3 q4 _ q12 _
                                                                                  (@Cash.Proof.normAtom _ _ q3) q10 (@Cash.Proof.ajs _ _ _ q12)) q26
                                                                                have q29 := And.right (@Cash.Rules.min_rule (Obj.El q2) q7 (b s) q3)
                                                                                let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b s) 1 Cash.Proof.eps)
                                                                                have q32 := @Cash.Proof.epsR (Obj.El q2) q7 (Cash.Proof.pre (b s) 1 Cash.Proof.eps)
                                                                                have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                                                have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q8) (@Eq.refl Bool true)
                                                                                let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                                have q36 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b s) 1 Cash.Proof.eps)) q35
                                                                                have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ l q31 _ _ (@Cash.Proof.normAtom _ _ _) q17 (@Cash.Proof.aj _ _ q31 _)) e
                                                                                have q39 := Cash.Proof.right1 _ _ _ _ _ q16 (@Cash.Proof.azr (Obj.El q2) q7 q31)
                                                                                have q40 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.aj (Obj.El q2) q7 q31 q12)
                                                                                have q41 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (b s) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q9 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                                                                let q46 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q46) rfl
                                                                                have q48 := Cash.Proof.mulL _ _ _ _ _ _ q34 q47 (@Cash.Proof.aj _ _ q35 _)
                                                                                have q51 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q11 q12)) => have q44 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                  (Cash.Proof.node q31 q12)) => have q37 := (Cash.Proof.heqMul _ _ _ q30 (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q36) :);
                                                                                  have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 (Cash.Proof.hadd _ _ _ _ _ q20 q38 q40) q42 :); (Cash.Proof.hfalse q43 :) :);
                                                                                  have q45 := (Or.resolve_left (Or.imp q25 q28 (And.right q29)) q44 :); have q49 := (Cash.Proof.hadd _ _ _ _ _ q20 (Cash.Proof.heqMul _ _ _ q45 q48)
                                                                                  (@Cash.Proof.left1 _ _ q11 q12 _ _ _ (@Cash.Proof.right0 _ _ q35 _ q12 _ _ (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _))
                                                                                  (@Cash.Proof.aj _ _ q11 _)) :); have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q49 (@Cash.Proof.both _ _ _ _ q11 _ _ _ _
                                                                                  (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :);
                                                                                  (Cash.Proof.hfalse q50 :)
                                                                                have q54 := @Cash.Proof.cLeaf (Obj.El q2) q7 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q54
                                                                                let q56 := Cash.Proof.pre (a s) 1 Cash.Proof.eps
                                                                                have q57 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
                                                                                have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (a s)) q55 q57
                                                                                have q60 := fun (q53 : max (a s) l = a s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q53
                                                                                have q63 := fun (q61 : max (a s) l = l) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ l q3 q11 _ _ (@Cash.Proof.normAtom
                                                                                  (Obj.El q2) q7 l) q55 (@Cash.Proof.aj _ _ q11 _)) q61
                                                                                have q65 := @Cash.Proof.cLeaf (Obj.El q2) q7 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (a s)) q65
                                                                                have q67 := @Cash.Proof.aj (Obj.El q2) q7 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                                                                have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 l) q66 q67
                                                                                have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 h
                                                                                have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 q4 _ q12 _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q10
                                                                                  (@Cash.Proof.ajs _ _ _ q12)) (And.left q29)
                                                                                have q71 := Cash.Proof.hadd _ _ _ _ _ q69 q70 (@Cash.Proof.left1 _ _ q11 _ _ _ _ (@Cash.Proof.right1 _ _ q12 _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                                                  (@Cash.Proof.aj _ _ q12 _)) (@Cash.Proof.aj _ _ q11 _))
                                                                                have q78 := fun (q52 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps)) q35)) =>
                                                                                  have q72 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q52 q71 (@Cash.Proof.both _ _ _ q35 q11 _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true))
                                                                                  (@Cash.Proof.right0 _ _ q12 _ q35 _ _ q9 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azl _ _ _)) :); have q74 := (fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq
                                                                                  (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46))) => have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q72
                                                                                  (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q65 (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :);
                                                                                  (Cash.Proof.hfalse q73 :) :); have q75 := (Or.resolve_left (Or.imp q60 q63 (And.right q21)) q74 :); have q76 := (Cash.Proof.hadd _ _ _ _ _ q52 q70
                                                                                  (@Cash.Proof.left1 _ _ _ q35 _ _ _ (@Cash.Proof.right0 _ _ q12 _ q35 _ _ q9 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                                                                                  have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q75 q76 (@Cash.Proof.both _ _ q11 _ _ _ _ _ _ q16 (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true))
                                                                                  (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q77 :)
                                                                                have q80 := fun (q1 : ¬q4 = l) => Or.elim (Or.imp q14 q19 (Cash.Proof.neCases _ _ _ q1)) q51 q78
                                                                                exact Classical.byContradiction q80)
theorem Cell.clip_left (c : s.Cell l r) : s.clip l = l := clip_fix c.1 (c.2.1.trans c.2.2)
theorem Cell.clip_right (c : s.Cell l r) : s.clip r = r := clip_fix (c.1.trans c.2.1) c.2.2

theorem Cell.muOn (c : s.Cell l r) : s.muOn l r = s.t * hlog (r/l) := by
  rw [Slot.muOn,c.clip_left,c.clip_right]
  have l0 : 0 < l := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) 1 l 7 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) 0 (Tropic.Op.sub q4 (HB.a (I s)) l) 7 rfl rfl
                         have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.a (I s)) l)) (Tropic.Op.leSub q4 (HB.a (I s)) l) (And.left c)
                         have q11 := Tropic.Lin.ofZero _ _ true (HB.a (I s)) _ (@Tropic.Lin.radd q4 _ _ _ q8 l _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ l))
                         have q13 := fun (q1 : ¬0 < l) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true l) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ l) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q6
                           (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ (HB.a
                           (I s)) _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) true (HB.a (I s)) true
                                                      (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                      (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@HB.a_pos _)) :)
                         exact Classical.byContradiction q13)
  have r0 : 0 < r := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 1 r 7 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 0 (Tropic.Op.sub q4 l r) 7 rfl rfl
                         have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 l r)) (Tropic.Op.leSub q4 l r) (And.left (And.right c))
                         have q11 := Tropic.Lin.ofZero _ _ true l _ (@Tropic.Lin.radd q4 _ _ _ q8 r _ q6 l _ (@Tropic.spot_intro q4 _ 2 l 7 rfl rfl) (@Tropic.Op.subRow q4 l r))
                         have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 2 l 7 rfl rfl
                         have q13 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
                         have q14 := @Iff.mp (0 < l) (¬Tropic.Good q4 true true l) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) l) l0
                         have q16 := fun (q1 : ¬0 < r) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true r) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ r) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ l _ _ _ q6
                           (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                           (Tropic.Lin.ofGood _ _ _ l _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) true l true (Tropic.Pack.spot
                                                                          (Nat.pow 7 2)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 q13 q14 :)
                         exact Classical.byContradiction q16)
  (suffices q0 : ∀ {l : ℝ}, 0 < l → ∀ {r : ℝ}, 0 < r → ∀ {s : Stamp}, s.t * (Real.log r - Real.log l) = s.t * Real.log (r / l) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q19 := @instMulHy._proof_1 ℝ Real.instMul (t s) (hlog r - hlog l)
      have q23 := @instSubHy._proof_1 ℝ Real.instSub (hlog r) (hlog l)
      have q31 := @instMulHy._proof_1 ℝ Real.instMul (t s) (hlog (r / l))
      have q32 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv r l
      have q49 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q47 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 l q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q46 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q44 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage r q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q43 := (fun
        (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), 0 < q10 (q15.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q11 q15) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 r) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog r) _ (fun i => Real.log (q10 (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 l) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog l) _ (fun i => Real.log (q2 (q8.run (q15.run i)))) q26 q28 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ l _ (fun i => q2 (q8.run (q15.run i))) q24 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (r / l) _ (fun i => q10
        (q15.run i) / q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q33) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (r / l)) _ q34 :); have q41 := (fun
        (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q15.stage s q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (t._proof_1 s) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t s) _ (fun i => (q17 i).t) (@Transfer.Prog.models_empty q15.stage) q21 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog r - hlog l) _ (fun i => Real.log (q10 (q15.run i)) - Real.log (q2 (q8.run (q15.run i)))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q29) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (r / l)) _ (fun i => Real.log (q10 (q15.run i) / q2 (q8.run (q15.run i)))) q22 q35 :); have q37 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q30) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q36) :); have q39 := (fun (q38 : ShelfModel.Sample) => @q0 _ (q9 (q15.run q38)) _ (q16 q38) (q17 q38) :); (Transfer.doneBase q15.stage _
        (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type Stamp) q41 :) :); (Transfer.dischargeProof _ _ _ r0 _ q14 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q8.stage Type ℝ) q44 :) :); (Transfer.dischargeProof _ _ _ l0 _ q7 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :)
      exact Transfer.doneClose _ _ q49); clear s l r muOn c l0 r0; intro l l0 r r0 s)
  rw [Real.log_div r0.ne' l0.ne']

theorem Cell.nuOn (c : s.Cell l r) : s.nuOn l r = s.t * (l⁻¹ - r⁻¹) := by
  rw [Slot.nuOn,c.clip_left,c.clip_right]

theorem muOn_full (s : Slot) : s.muOn s.a s.b = s.mu := by
  rw [s.full.muOn,mu]
  (suffices q0 : ∀ (s : Stamp), s.t * Real.log (s.b / s.a) = s.t * Band.ell s.toBand from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := b s / a s
      have q5 := @instMulHy._proof_1 ℝ Real.instMul (t s) (hlog q4)
      have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (b s) (a s)
      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (t._proof_1 s) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (t s) _ (fun i => (q2 i).t) (@Transfer.Prog.models_empty q1) q7 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q10 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a s) _ (fun i => (q2 i).a) q13 q14 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => (q2 i).b / (q2 i).a) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q4) _ (fun i => Real.log ((q2 i).b / (q2 i).a)) q8 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (I s)) _ q11 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ell s) _ (fun i => Band.ell (q2 i).toBand) q8 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (t s) (ell s)) _ q20 :);
        have q22 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q18) q21 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q25 :)
      exact Transfer.doneClose _ _ q27); clear s; intro s)
  rfl

theorem nuOn_full (s : Slot) : s.nuOn s.a s.b = s.nu := s.full.nuOn

theorem muOn_add (s : Slot) (l m r : ℝˢ) :
    s.muOn l m + s.muOn m r = s.muOn l r := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := fixed ℝ
                                                let q3 := muOn s l m + muOn s m r
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                                                have q7 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (hlog (clip s l)) 1 Cash.Proof.eps)
                                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q7) rfl
                                                let q9 := Cash.Proof.pre (hlog (clip s r)) 1 Cash.Proof.eps
                                                have q10 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q9)
                                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                let q12 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre (hlog (clip s l)) 1 Cash.Proof.eps)
                                                let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                let q14 := Cash.Proof.pre (t s) 1 q9
                                                let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                have q16 := Cash.Proof.mulR _ _ _ _ _ _ q8 q11 (@Cash.Proof.ajs (Obj.El q2) q6 q13 q15)
                                                have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _
                                                  (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ _ _)) q16
                                                let q18 := Cash.Proof.pre (hlog (clip s m)) 1 Cash.Proof.eps
                                                have q19 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q18)
                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                let q21 := Cash.Proof.pre (t s) 1 q18
                                                have q22 := @Cash.Proof.ajs (Obj.El q2) q6 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                                have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _
                                                  (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q8 q20 q22)
                                                have q24 := @Cash.Proof.normAtom (Obj.El q2) q6 (hlog (clip s r))
                                                have q25 := @Cash.Proof.normAtom (Obj.El q2) q6 (hlog (clip s m))
                                                have q26 := @Cash.Proof.cLeaf (Obj.El q2) q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q27 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                                have q28 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q25 q26) q27
                                                have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                                have q30 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q15
                                                have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q28 (Cash.Proof.mulR _ _ _ _ _ _ q29 q11 q30)
                                                have q32 := Cash.Proof.normAdd _ _ _ _ _ q23 q31 (@Cash.Proof.right1 _ _ q15 _ _ q13 _ (@Cash.Proof.left0 _ _ _ q13 _ _ q13 (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) (@Cash.Proof.azl _ _ q13))
                                                  (@Cash.Proof.aj _ _ q15 q13))
                                                have q33 := @Cash.Proof.cLeaf (Obj.El q2) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q34 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q35 := @Cash.Proof.both (Obj.El q2) _ q15 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl
                                                  (Obj.El q2) q6 Cash.Proof.z)
                                                let q36 := muOn s l m + t s * (hlog (clip s r) - hlog (clip s m))
                                                have q37 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg q36 _ _ q32 q35) q35
                                                have q38 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (muOn s l r)) => Cash.Proof.certify _ _ _ _ q37 q4
                                                have q41 := fun (q39 : Cash.Proof.cmp Cash.Proof.Kind.gt (muOn s l r) q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q36 _ _ _ _ q32
                                                  (@Cash.Proof.normNeg _ _ _ _ _ q17 q35) q35) q39
                                                have q43 := @Cash.Proof.mzl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                have q44 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Obj.El q2) q6) q43
                                                have q46 := fun (q42 : Cash.Proof.Holds (K := Obj.El q2) Cash.Proof.Kind.gt Cash.Proof.z) => have q45 := (Cash.Proof.hadd _ _ _ _ _ q42 q44 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :);
                                                  (Cash.Proof.hfalse q45 :)
                                                have q49 := fun (q1 : ¬q3 = muOn s l r) => have q47 := (Or.resolve_left (Or.imp q38 q41 (Cash.Proof.neCases _ _ _ q1)) q46 :); have q48 := (Cash.Proof.hadd _ _ _ _ _ q47 (@Cash.Proof.hz
                                                  (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q48 :)
                                                exact Classical.byContradiction q49)
theorem nuOn_add (s : Slot) (l m r : ℝˢ) :
    s.nuOn l m + s.nuOn m r = s.nuOn l r := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := fixed ℝ
                                                let q3 := nuOn s l m + nuOn s m r
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                                                have q7 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (clip s l)⁻¹ 1 Cash.Proof.eps)
                                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q7) rfl
                                                let q9 := Cash.Proof.pre (clip s r)⁻¹ 1 Cash.Proof.eps
                                                have q10 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q9)
                                                have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                                                let q12 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre (clip s l)⁻¹ 1 Cash.Proof.eps)
                                                let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                let q14 := Cash.Proof.pre (t s) 1 q9
                                                let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                have q16 := Cash.Proof.mulR _ _ _ _ _ _ q8 q11 (@Cash.Proof.ajs (Obj.El q2) q6 q13 q15)
                                                have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _
                                                  (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q16
                                                let q18 := Cash.Proof.pre (clip s m)⁻¹ 1 Cash.Proof.eps
                                                have q19 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q18)
                                                have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                                                let q21 := Cash.Proof.pre (t s) 1 q18
                                                have q22 := @Cash.Proof.ajs (Obj.El q2) q6 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                                have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _
                                                  (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q8 q20 q22)
                                                have q24 := @Cash.Proof.normAtom (Obj.El q2) q6 ((clip s m)⁻¹)
                                                have q25 := @Cash.Proof.normAtom (Obj.El q2) q6 ((clip s r)⁻¹)
                                                have q26 := @Cash.Proof.cLeaf (Obj.El q2) q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q27 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                have q28 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q25 q26) q27
                                                have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                have q30 := @Cash.Proof.aj (Obj.El q2) q6 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                                                have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q28 (Cash.Proof.mulR _ _ _ _ _ _ q11 q29 q30)
                                                have q32 := Cash.Proof.normAdd _ _ _ _ _ q23 q31 (@Cash.Proof.left0 _ _ _ q13 _ q15 _ (@Cash.Proof.right1 _ _ q15 _ _ _ q15 (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) (@Cash.Proof.azr _ _ q15))
                                                  (@Cash.Proof.aj _ _ q15 q13))
                                                have q33 := @Cash.Proof.cLeaf (Obj.El q2) q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q34 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q35 := @Cash.Proof.both (Obj.El q2) _ q15 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl
                                                  (Obj.El q2) q6 Cash.Proof.z)
                                                let q36 := nuOn s l m + t s * ((clip s m)⁻¹ - (clip s r)⁻¹)
                                                have q37 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg q36 _ _ q32 q35) q35
                                                have q38 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (nuOn s l r)) => Cash.Proof.certify _ _ _ _ q37 q4
                                                have q41 := fun (q39 : Cash.Proof.cmp Cash.Proof.Kind.gt (nuOn s l r) q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q36 _ _ _ _ q32
                                                  (@Cash.Proof.normNeg _ _ _ _ _ q17 q35) q35) q39
                                                have q43 := @Cash.Proof.mzl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                have q44 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz (Obj.El q2) q6) q43
                                                have q46 := fun (q42 : Cash.Proof.Holds (K := Obj.El q2) Cash.Proof.Kind.gt Cash.Proof.z) => have q45 := (Cash.Proof.hadd _ _ _ _ _ q42 q44 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :);
                                                  (Cash.Proof.hfalse q45 :)
                                                have q49 := fun (q1 : ¬q3 = nuOn s l r) => have q47 := (Or.resolve_left (Or.imp q38 q41 (Cash.Proof.neCases _ _ _ q1)) q46 :); have q48 := (Cash.Proof.hadd _ _ _ _ _ q47 (@Cash.Proof.hz
                                                  (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z) :); (Cash.Proof.hfalse q48 :)
                                                exact Classical.byContradiction q49)

theorem muOn_self (s : Slot) (l : ℝˢ) : s.muOn l l = 0 := by simp [muOn]
theorem nuOn_self (s : Slot) (l : ℝˢ) : s.nuOn l l = 0 := by simp [nuOn]

theorem clip_mono (s : Slot) (h : l ≤ r) : s.clip l ≤ s.clip r := by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := fixed ℝ
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
                                                                      let q6 := max (a s) l
                                                                      let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                      have q8 := @Cash.Proof.cLeaf (Obj.El q2) q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q6) q8
                                                                      let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                      have q11 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a s) 1 Cash.Proof.eps)) q10
                                                                      have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (a s)) q9 q11
                                                                      have q14 := fun (q3 : max (a s) l = a s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q3
                                                                      have q17 := fun (q15 : max (a s) l = l) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ l q6 _ q10 _ (@Cash.Proof.normAtom _ _ l) q9
                                                                        (@Cash.Proof.aj _ _ _ q10)) q15
                                                                      have q18 := And.right (@Cash.Rules.max_rule (Obj.El q2) q5 (a s) l)
                                                                      have q20 := And.right (@Cash.Rules.min_rule (Obj.El q2) q5 (b s) q6)
                                                                      have q21 := @Cash.Proof.normAtom (Obj.El q2) q5 (min (b s) q6)
                                                                      let q22 := Cash.Proof.pre (min (b s) q6) 1 Cash.Proof.eps
                                                                      have q23 := @Cash.Proof.cLeaf (Obj.El q2) q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                                      have q25 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q24
                                                                      have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q6) (Cash.Proof.normNeg _ _ _ q21 q23) q25
                                                                      have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left q20)
                                                                      let q29 := max (a s) r
                                                                      have q30 := @Cash.Proof.normAtom (Obj.El q2) q5 (min (b s) q29)
                                                                      let q31 := Cash.Proof.pre (min (b s) q29) 1 Cash.Proof.eps
                                                                      have q32 := @Cash.Proof.cLeaf (Obj.El q2) q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b s) 1 Cash.Proof.eps)
                                                                      let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                                                                      have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (b s)) (Cash.Proof.normNeg _ _ _ q30 q32) (@Cash.Proof.ajs (Obj.El q2) q5 q33 q34)
                                                                      have q37 := fun (q28 : min (b s) q29 = b s) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q28
                                                                      have q40 := fun (q38 : min (b s) q29 = q29) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q29 _ _ q34 _ (@Cash.Proof.normAtom _ _ q29)
                                                                        (Cash.Proof.normNeg _ _ _ q30 q32) (@Cash.Proof.aj _ _ _ q34)) q38
                                                                      have q41 := And.right (@Cash.Rules.min_rule (Obj.El q2) q5 (b s) q29)
                                                                      let q43 := Cash.Proof.node q34 q33
                                                                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q31) (@Eq.refl Bool true)
                                                                      have q45 := @Cash.Proof.epsR (Obj.El q2) q5 (Cash.Proof.pre (b s) 1 Cash.Proof.eps)
                                                                      have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q45 rfl
                                                                      have q47 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (b s) 1 Cash.Proof.eps))
                                                                      have q49 := And.left (@Cash.Rules.min_rule (Obj.El q2) q5 (b s) q6)
                                                                      have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ q33 q24 _ (@Cash.Proof.normAtom (Obj.El q2) q5 (b s))
                                                                        (Cash.Proof.normNeg _ _ _ q21 q23) (@Cash.Proof.ajs _ _ q33 q24)) q49
                                                                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                                      have q53 := @Cash.Proof.both (Obj.El q2) _ q52 q34 q24 q33 Cash.Proof.z q43 q43 q23 (@Cash.Proof.aj (Obj.El q2) q5 q34 q33) (@Cash.Proof.azl (Obj.El q2) q5 q43)
                                                                      let q57 := Cash.Proof.pre q29 1 Cash.Proof.eps
                                                                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q57) rfl
                                                                      have q59 := Cash.Proof.mulL _ _ _ _ _ _ q58 q44 (@Cash.Proof.aj _ _ _ _)
                                                                      have q61 := And.left (@Cash.Rules.max_rule (Obj.El q2) q5 (a s) r)
                                                                      have q62 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (a s) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (a s)) q62
                                                                      have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q29) q63 (@Cash.Proof.aj _ _ _ _)
                                                                      have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 q61
                                                                      have q71 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre l 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) q71
                                                                      have q73 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps))
                                                                      have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q72 q73
                                                                      have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 h
                                                                      have q77 := And.right (@Cash.Rules.max_rule (Obj.El q2) q5 (a s) r)
                                                                      have q78 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q78
                                                                      have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q29) q79 (@Cash.Proof.aj _ _ _ _)
                                                                      have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q80 (And.left q77)
                                                                      have q83 := @Cash.Proof.right1 (Obj.El q2) _ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                        (Cash.Proof.pre r 1 Cash.Proof.eps)) Cash.Proof.z q10 q78 (@Cash.Proof.azr (Obj.El q2) q5 q10)
                                                                      have q84 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre l 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q85 := @Cash.Proof.cLeaf (Obj.El q2) q5 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                      have q86 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) q52 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) Cash.Proof.z q52 q85 (@Cash.Proof.azl (Obj.El q2) q5 q52)
                                                                      have q87 := Cash.Proof.both _ _ _ _ _ _ _ q84 q86 (@Cash.Proof.azl (Obj.El q2) q5 q52)
                                                                      have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q83 (@Cash.Proof.aj (Obj.El q2) q5 q52 q10)
                                                                      have q92 := fun (q1 : ¬clip s l ≤ clip s r) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q34 _ q21
                                                                        (Cash.Proof.normNeg _ _ _ q30 q32) (@Cash.Proof.aj _ _ _ q34)) (Cash.Proof.negLE _ _ _ q1) :); have q55 := (fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq q43) =>
                                                                        have q48 := (Cash.Proof.heqMul _ _ _ q42 (Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q47) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q48
                                                                        (Cash.Proof.hadd _ _ _ _ _ q51 q50 q53) (@Cash.Proof.both _ _ _ _ q34 q33 _ _ _ q32 (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) :);
                                                                        (Cash.Proof.hfalse q54 :) :); have q56 := (Or.resolve_left (Or.imp q37 q40 (And.right q41)) q55 :); have q60 := (Cash.Proof.hadd _ _ _ _ _
                                                                        (Cash.Proof.heqMul _ _ _ q56 q59) q51 (@Cash.Proof.both _ _ _ _ q52 q34 _ _ _ (@Cash.Proof.aj _ _ _ q52) q32 (@Cash.Proof.azr _ _ _)) :); have q69 := (fun
                                                                        (q19 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a s) 1 Cash.Proof.eps)) q10)) =>
                                                                        have q66 := (Cash.Proof.hadd _ _ _ _ _ q65 q19 (@Cash.Proof.left1 _ _ _ _ _ q10 _ (@Cash.Proof.right0 _ _ _ q10 _ _ q10 (@Cash.Proof.cLeaf _ _ _ _ _
                                                                        (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q10)) (@Cash.Proof.aj _ _ _ q10)) :); have q67 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q66
                                                                        (@Cash.Proof.right0 _ _ _ q10 _ q52 _ (@Cash.Proof.left0 _ _ _ q52 _ _ q52 (@Cash.Proof.cLeaf _ _ q57 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q52))
                                                                        (@Cash.Proof.aj _ _ q52 q10)) :); have q68 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q67 (@Cash.Proof.both _ _ q24 _ q52 q10 _ _ _
                                                                        (@Cash.Proof.cLeaf _ _ q22 _ _ (@Eq.refl Bool true)) q8 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q68 :) :);
                                                                        have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q75 q60 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q91 := (fun
                                                                        (q70 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps)) q10)) =>
                                                                        have q82 := (Cash.Proof.hadd _ _ _ _ _ q81 q70 (@Cash.Proof.both _ _ _ _ _ q10 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.ajs _ _ _ q10) (@Cash.Proof.aj _ _ _ _)) :);
                                                                        have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q76 q82 q88 :); have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q89
                                                                        (@Cash.Proof.both _ _ q24 _ q52 q10 _ _ _ (@Cash.Proof.cLeaf _ _ q22 _ _ (@Eq.refl Bool true)) q8 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q90 :) :);
                                                                        (Or.elim (Or.imp q14 q17 (And.right q18)) q69 q91 :)
                                                                      exact Classical.byContradiction q92)

theorem muOn_nonneg (s : Slot) (h : l ≤ r) : 0 ≤ s.muOn l r := by
  apply mul_nonneg s.t_pos.le
  have p : 0 < s.clip l := by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h => clip s l) fun h => HB.a (I s)) }) 1 (clip s l) 7 rfl rfl
                               have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h => clip s l) fun h => HB.a (I s)) }) 0 (Tropic.Op.sub q4 (HB.a
                                 (I s)) (clip s l)) 7 rfl rfl
                               have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.a (I s)) (clip s l))) (Tropic.Op.leSub q4 (HB.a (I s)) (clip s l)) (And.left (clip_bounds s l))
                               have q11 := Tropic.Lin.ofZero _ _ true (HB.a (I s)) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                               have q13 := fun (q1 : ¬0 < clip s l) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (clip s l)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ (HB.a
                                 (I s)) _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                 (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h => clip s l)
                                                                                           fun h => HB.a (I s)) }) true (HB.a (I s)) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@HB.a_pos _)) :)
                               exact Classical.byContradiction q13)
  have h' := s.clip_mono h
  rw [sub_nonneg]
  (suffices q0 : ∀ (x7 : Stamp), ∀ {x8 : ℝ}, (0 < min x7.b (max x7.a x8)) → ∀ {x10 : ℝ}, (min x7.b (max x7.a x8) ≤ min x7.b (max x7.a x10)) → @LE.le ℝ Real.instPreorder.toLE (Real.log (min x7.b (max x7.a x8))) (Real.log (min x7.b
     (max x7.a x10))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q8 := @instMinHy._proof_1 ℝ Real.instMin (b s) (max (a s) l)
      have q31 := @instMinHy._proof_1 ℝ Real.instMin (b s) (max (a s) r)
      have q65 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q63 := (fun (q2 : ShelfModel.Sample → Stamp)
        (q3 : Rep q1 s q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q11 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (a s) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q14 :); have q61 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 l q4) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ l _ q4 q15 q5 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (a s) l) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (max (a s) l) _ (fun i => max (q2 i).a (q4 i)) q13 q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (clip s l) _ (fun i => min (q2 i).b (max (q2 i).a (q4 i))) q7
        (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q60 := (fun (q21 : Reidx q1) (q22 : ∀ (i : ShelfModel.Sample), 0 < min (q2 (q21.run i)).b (max (q2
        (q21.run i)).a (q4 (q21.run i)))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 (q21.run i)).toBand) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ s q2 q3 q21))) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (b s) _ (fun i => (q2 (q21.run i)).b) (@Transfer.Prog.models_empty q21.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax
        (a s) l) _ (@Transfer.Prog.models_push _ _ _ q6 _ l _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.a._proof_1 (I s)) _ q25))
        (@Rep.reidx q1 q6 _ l q4 q5 q21)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (max (a s) l) _ (fun i => max (q2 (q21.run i)).a (q4 (q21.run i))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (clip s l) _ (fun i => min (q2 (q21.run i)).b (max (q2 (q21.run i)).a (q4 (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q29) :); have q58 := (fun (q23 : ShelfModel.Sample → ℝ)
        (q24 : Rep q21.stage r q23) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (a s) r) _ (@Transfer.Prog.models_push _ _ _ q6 _ r _ q23 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _
        (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.a._proof_1 (I s)) _ q25)) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (max (a s) r) _ (fun i => max (q2 (q21.run i)).a
        (q23 i)) q27 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (clip s r) _ (fun i => min (q2 (q21.run i)).b (max (q2 (q21.run i)).a (q23 i))) q30 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q33) :);
        have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q57 := (fun (q36 : Reidx q21.stage) (q37 : ∀ (i : ShelfModel.Sample), min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run (q36.run i))).a (q4 (q21.run
        (q36.run i)))) ≤ min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run (q36.run i))).a (q23 (q36.run i)))) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q2 (q21.run (q36.run i)))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q21) q36) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _
        (fun i => (q2 (q21.run (q36.run i))).toBand) (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
        (b s) _ (fun i => (q2 (q21.run (q36.run i))).b) (@Transfer.Prog.models_empty q36.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (a s) l) _
        (@Transfer.Prog.models_push _ _ _ q6 _ l _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.a._proof_1 (I s)) _ q40)) (@Rep.reidx _ q6 _ l _
        (@Rep.reidx q1 q6 _ l q4 q5 q21) q36)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (max (a s) l) _ (fun i => max (q2 (q21.run (q36.run i))).a (q4 (q21.run (q36.run i)))) q42 q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (clip s l) _ (fun i => min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run (q36.run i))).a (q4 (q21.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q44) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (clip s l)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog (clip s l)) _ (fun i => Real.log
        (min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run (q36.run i))).a (q4 (q21.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax
        (a s) r) _ (@Transfer.Prog.models_push _ _ _ q6 _ r _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.a._proof_1 (I s)) _ q40))
        (@Rep.reidx _ q6 _ r q23 q24 q36)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (max (a s) r) _ (fun i => max (q2 (q21.run (q36.run i))).a (q23 (q36.run i))) q42 q48 :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ (clip s r) _ (fun i => min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run (q36.run i))).a (q23 (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q49) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (clip s r)) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog (clip s r)) _ (fun i => Real.log (min (q2 (q21.run (q36.run i))).b (max (q2 (q21.run
        (q36.run i))).a (q23 (q36.run i))))) q47 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ (q22 (q36.run q54)) (q37 q54) :);
        (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ h' _ q35 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℝ) q58 :) :);
        (Transfer.dischargeProof _ _ _ p _ q20 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q63 :)
      exact Transfer.doneClose _ _ q65); clear l r muOn_nonneg s h p h'; intro s l p r h')
  exact Real.log_le_log p h'

theorem nuOn_nonneg (s : Slot) (h : l ≤ r) : 0 ≤ s.nuOn l r := by
  apply mul_nonneg s.t_pos.le
  exact sub_nonneg.mpr ((inv_le_inv₀ (by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s r)) (Tropic.fork q4 1 (fun h => clip s r) fun h => HB.a (I s)) }) 1
                                            (clip s r) 7 rfl rfl
                                          have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s r)) (Tropic.fork q4 1 (fun h => clip s r) fun h => HB.a (I s)) }) 0
                                            (Tropic.Op.sub q4 (HB.a (I s)) (clip s r)) 7 rfl rfl
                                          have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.a (I s)) (clip s r))) (Tropic.Op.leSub q4 (HB.a (I s)) (clip s r)) (And.left (clip_bounds s r))
                                          have q11 := Tropic.Lin.ofZero _ _ true (HB.a (I s)) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                          have q13 := fun (q1 : ¬0 < clip s r) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (clip s r)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ (HB.a
                                            (I s)) _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                            (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s r)) (Tropic.fork q4 1 (fun h =>
                                                                                                      clip s r) fun h => HB.a (I s)) }) true (HB.a (I s)) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _
                                            (@Tropic.Op.ltNot q4 _ _) (@HB.a_pos _)) :)
                                          exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h =>
                                                                                       clip s l) fun h => HB.a (I s)) }) 1 (clip s l) 7 rfl rfl
                                                                                     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h =>
                                                                                       clip s l) fun h => HB.a (I s)) }) 0 (Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) 7 rfl rfl
                                                                                     have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.a (I s)) (clip s l))) (Tropic.Op.leSub q4 (HB.a (I s)) (clip s l)) (And.left
                                                                                       (clip_bounds s l))
                                                                                     have q11 := Tropic.Lin.ofZero _ _ true (HB.a (I s)) _ (@Tropic.Lin.radd q4 _ _ _ q8 _ _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl)
                                                                                       (@Tropic.Op.subRow q4 _ _))
                                                                                     have q13 := fun (q1 : ¬0 < clip s l) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (clip s l)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :);
                                                                                       have q7 := (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q6 (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q8 q9) :);
                                                                                       (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) (clip s l)) (Tropic.fork q4 1 (fun h => clip s l)
                                                                                          fun h => HB.a (I s)) }) true (HB.a (I s)) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@HB.a_pos _)) :)
                                                                                     exact Classical.byContradiction q13))).mpr (s.clip_mono h))

private theorem width (p : 0 < l) (q : 0 < r) :
    r - l ≤ r * hlog (r/l) ∧ l * hlog (r/l) ≤ r - l := by
  (suffices qqq0 : ∀ {l : ℝ}, 0 < l → ∀ {r : ℝ}, 0 < r → r - l ≤ r * Real.log (r / l) ∧ l * Real.log (r / l) ≤ r - l from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed ℝ
      let qq21 := hlog (r / l)
      have qq22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv r l
      have qq42 := fun (qq1 : ShelfModel.Stage) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ 0) :); have qq40 := (fun (qq2 : ShelfModel.Sample → ℝ)
        (qq3 : Rep qq1 l qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ l _ qq2 qq5 qq3 :); have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq6 :); have qq39 := (fun (qq8 : Reidx qq1)
        (qq9 : ∀ (i : ShelfModel.Sample), 0 < qq2 (qq8.run i)) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq8.stage) (@Transfer.tr_std qq8.stage ℝ 0) :); have qq37 := (fun
        (qq10 : ShelfModel.Sample → ℝ) (qq11 : Rep qq8.stage r qq10) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ r _ qq10 qq12 qq11 :); have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq13 :);
        have qq36 := (fun (qq15 : Reidx qq8.stage) (qq16 : ∀ (i : ShelfModel.Sample), 0 < qq10 (qq15.run i)) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ r _ (fun i => qq10 (qq15.run i))
        (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx qq11 qq15) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ l _ (fun i => qq2 (qq8.run (qq15.run i))) qq17 (Rep.reidx (Rep.reidx qq3 qq8) qq15) :);
        have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub r l) _ qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (r - l) _ (fun i => qq10 (qq15.run i) - qq2 (qq8.run (qq15.run i)))
        (@Transfer.Prog.models_empty qq15.stage) qq19 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (r / l) _ (fun i => qq10 (qq15.run i) / qq2 (qq8.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ qq22 _ qq18) :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (r / l)) _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq21 _ (fun i => Real.log (qq10
        (qq15.run i) / qq2 (qq8.run (qq15.run i)))) qq17 qq24 :); have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul r qq21) _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _
        (r * qq21) _ (fun i => qq10 (qq15.run i) * Real.log (qq10 (qq15.run i) / qq2 (qq8.run (qq15.run i)))) qq20 qq26 :); have qq28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq27 :);
        have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul l qq21) _ (@Transfer.Prog.models_push _ _ _ qq4 _ qq21 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ l _ _
        (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq15)) qq24) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (l * qq21) _ (fun i => qq2 (qq8.run (qq15.run i)) * Real.log (qq10
        (qq15.run i) / qq2 (qq8.run (qq15.run i)))) (@Transfer.Prog.models_empty qq15.stage) qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (r - l) _ (fun i => qq10 (qq15.run i) - qq2 (qq8.run
        (qq15.run i))) qq30 qq19 :); have qq32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq31 :); have qq34 := (fun (qq33 : ShelfModel.Sample) => qqq0 (qq9 (qq15.run qq33)) (qq16 qq33) :); have qq35 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ qq28 qq32) qq34 :); (Transfer.doneBase qq15.stage _ qq35 :) :); (Transfer.dischargeProof _ _ _ q _ qq14 qq36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq8.stage Type ℝ) qq37 :) :);
        (Transfer.dischargeProof _ _ _ p _ qq7 qq39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq40 :)
      exact Transfer.doneClose _ _ qq42); clear l r width p q; intro l p r q)
  have := Real.one_sub_inv_le_log_of_pos (div_pos q p)
  rw [inv_div] at this
  have := Real.log_le_sub_one_of_pos (div_pos q p)
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qqi1
                      let qq2 := Real.log (r / l)
                      let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let qq5 := Cash.Proof.pre r 1 Cash.Proof.eps
                      have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq6
                      let qq8 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
                      have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq7 (@Cash.Proof.azl ℝ qq4 qq8)
                      have qq11 := fun (qq3 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq9 qq3
                      let qq13 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                      have qq14 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                      have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                      have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) (@Cash.Proof.normAtom ℝ qq4 (r⁻¹)) qq15
                      have qq17 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre r 1 qq13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.aj ℝ _ _ _)
                      have qq20 := fun (qq12 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq12
                      have qq21 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 r))
                      have qq23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                      let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
                      have qq25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq23 (@Cash.Proof.azr ℝ qq4 qq24)
                      have qq26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq25 q
                      have qq27 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq29 := fun (qq22 : Cash.Proof.Holds Cash.Proof.Kind.eq qq8) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq22 qq26 qq27)
                      have qq30 := Or.resolve_left (Or.imp qq11 qq20 (And.right (And.right qq21))) qq29
                      have qq31 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre l 1 Cash.Proof.eps)
                      have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq31 rfl
                      have qq33 := Cash.Proof.preR l _ _ _ 1 (@Cash.Proof.epsR ℝ qq4 qq13)
                      have qq34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 qq33) rfl
                      have qq35 := Cash.Proof.mulL _ _ _ _ _ _ qq32 qq34 (@Cash.Proof.aj ℝ _ _ _)
                      have qq36 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                      have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 rfl
                      have qq38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 l) (@Cash.Proof.normAtom ℝ qq4 (r⁻¹)) qq37
                      let qq39 := Cash.Proof.pre l 1 qq13
                      have qq40 := @Cash.Proof.cLeaf ℝ qq4 qq39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq41 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 l r) qq38) qq40
                      have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq41 (@Cash.Proof.aj ℝ _ _ _)
                      have qq43 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq44 := @Cash.Proof.cLeaf ℝ qq4 qq39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq45 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                      have qq46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (Cash.Proof.normNeg _ _ _ qq42 qq45) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have qq47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq46 qqi1
                      have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                      have qq49 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                      have qq50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 qq49) rfl
                      let qq51 := Cash.Proof.pre r 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                      let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq51
                      have qq53 := Cash.Proof.mulR _ _ _ _ _ _ qq48 qq50 (@Cash.Proof.ajs ℝ qq4 qq8 qq52)
                      have qq54 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq39)
                      have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
                      have qq56 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.node qq52 qq8) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 qq39))
                      have qq57 := Cash.Proof.hmul _ _ _ _ _ qq26 qq47 (Cash.Proof.mulR _ _ _ _ _ _ qq53 qq55 qq56)
                      have qq58 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre l 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 l) qq58
                      have qq60 := @Cash.Proof.ajs ℝ qq4 qq24 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps))
                      have qq61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) qq59 qq60
                      have qq62 := @Cash.Proof.cLeaf ℝ qq4 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 r) (@Cash.Proof.normAtom ℝ qq4 qq2) qq50
                      let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq51
                      have qq65 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps)) (Cash.Proof.node qq64 qq24)
                      have qq66 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq24 qq64) qq65
                      have qq67 := Cash.Proof.normSub _ _ _ _ _ qq61 (Cash.Proof.normNeg _ _ _ qq63 qq62) qq66
                      have qq71 := fun (qq1 : ¬r - l ≤ r * qq2) => have qq68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq67 (Cash.Proof.negLE _ _ _ qq1) :); have qq69 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq57 qq68
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ qq52 qq8 qq64 qq24 _ _ _ qq62 qq27 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                        have qq70 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq30 qq35) qq69 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq58 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :);
                        (Cash.Proof.hfalse qq70 :)
                      exact Classical.byContradiction qq71)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let qq4 := Cash.Proof.pre l 1 Cash.Proof.eps
                      have qq5 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 l) qq5
                      let qq7 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq4
                      have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) qq6 (@Cash.Proof.azl ℝ qq3 qq7)
                      have qq10 := fun (qq2 : l = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq8 qq2
                      have qq12 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre l⁻¹ 1 Cash.Proof.eps)
                      have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL l _ _ _ 1 qq12) rfl
                      have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 l) (@Cash.Proof.normAtom ℝ qq3 (l⁻¹)) qq13
                      let qq15 := Cash.Proof.pre l 1 (Cash.Proof.pre l⁻¹ 1 Cash.Proof.eps)
                      have qq16 := @Cash.Proof.cLeaf ℝ qq3 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) (Cash.Proof.normNeg _ _ _ qq14 qq16) (@Cash.Proof.aj ℝ _ _ _)
                      have qq19 := fun (qq11 : l * l⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq17 qq11
                      have qq20 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq3 l))
                      have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                      let qq23 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq4
                      have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 l) qq22 (@Cash.Proof.azr ℝ qq3 qq23)
                      have qq25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq24 p
                      have qq26 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq28 := fun (qq21 : Cash.Proof.Holds Cash.Proof.Kind.eq qq7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq21 qq25 qq26)
                      have qq29 := Or.resolve_left (Or.imp qq10 qq19 (And.right (And.right qq20))) qq28
                      let qq30 := Cash.Proof.pre r 1 Cash.Proof.eps
                      have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq30) rfl
                      have qq32 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR ℝ qq3 qq15)
                      have qq33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq32 rfl
                      have qq34 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq30) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 qq15))
                      have qq35 := Cash.Proof.heqMul _ _ _ qq29 (Cash.Proof.mulL _ _ _ _ _ _ qq31 qq33 qq34)
                      have qq36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 qq12) rfl
                      have qq37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) (@Cash.Proof.normAtom ℝ qq3 (l⁻¹)) qq36
                      have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq38
                      have qq40 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq3 r l) qq37) qq39 (@Cash.Proof.ajs ℝ _ _ _)
                      let qq41 := Cash.Proof.pre (Real.log (r / l)) 1 Cash.Proof.eps
                      have qq42 := @Cash.Proof.cLeaf ℝ qq3 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Real.log (r / l))) qq42
                      let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq41
                      have qq45 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq44
                      have qq46 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 (Cash.Proof.pre l⁻¹ 1 Cash.Proof.eps)))
                      have qq47 := Cash.Proof.normSub _ _ _ _ _ qq40 qq43 (Cash.Proof.left0 _ _ _ _ _ qq45 qq46)
                      have qq48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq47 this
                      have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq4) rfl
                      have qq50 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq41)
                      have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq50 rfl
                      let qq52 := Cash.Proof.pre l 1 qq41
                      let qq53 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq52
                      have qq54 := Cash.Proof.mulR _ _ _ _ _ _ qq49 qq51 (@Cash.Proof.ajs ℝ qq3 qq7 qq53)
                      have qq55 := Cash.Proof.preR r _ _ _ 1 (Cash.Proof.preL l _ _ _ 1 qq12)
                      have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq55 rfl
                      let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 qq15)
                      have qq58 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.node qq53 qq7) qq57
                      have qq59 := Cash.Proof.hmul _ _ _ _ _ qq25 qq48 (Cash.Proof.mulR _ _ _ _ _ _ qq54 qq56 qq58)
                      have qq60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq50 rfl
                      let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                      have qq62 := @Cash.Proof.normMul ℝ _ l (Real.log (r / l)) qq23 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) qq61 (@Cash.Proof.normAtom ℝ qq3 l) (@Cash.Proof.normAtom ℝ qq3 (Real.log (r / l))) qq60
                      have qq63 := @Cash.Proof.cLeaf ℝ qq3 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq64 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq63 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                      have qq65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ r l _ qq7 _ (@Cash.Proof.normAtom ℝ qq3 r) qq6 (@Cash.Proof.ajs ℝ _ _ qq7)) qq64
                      have qq66 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq61 qq23) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq30)
                      have qq67 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq61 qq23) qq66
                      have qq69 := @Cash.Proof.aj ℝ qq3 qq57 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq30)
                      have qq70 := @Cash.Proof.cLeaf ℝ qq3 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq71 := @Cash.Proof.both ℝ _ qq53 qq7 qq61 qq23 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq70 qq26 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                      have qq72 := @Cash.Proof.left1 ℝ _ qq57 (Cash.Proof.node qq53 qq7) (Cash.Proof.node qq61 qq23) Cash.Proof.z qq57 qq71 (@Cash.Proof.azr ℝ qq3 qq57)
                      have qq75 := fun (qq1 : ¬l * Real.log (r / l) ≤ r - l) => have qq68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq62 qq65 qq67) (Cash.Proof.negLE _ _ _ qq1) :);
                        have qq73 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq59 qq68 (Cash.Proof.right0 _ _ _ _ _ qq72 qq69) :); have qq74 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq35 qq73 (@Cash.Proof.both ℝ _ _ _ qq57 _ _ _ _
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq63 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq74 :)
                      exact Classical.byContradiction qq75))

set_option maxHeartbeats 4000000 in
theorem Cell.width (c : s.Cell l r) :
    s.t * (r-l) ≤ r * s.muOn l r ∧ l * s.muOn l r ≤ s.t * (r-l) := by
  rw [c.muOn]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := hlog (r / l)
   let q4 := t s * q3
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   let q8 := Cash.Proof.pre (t s) 1 Cash.Proof.eps
   have q9 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q7 q9
   have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (t_pos s)
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q13 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q14
   have q16 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q17 := Cash.Proof.pre l 1 Cash.Proof.eps
   have q18 := @Cash.Proof.cLeaf (Obj.El q2) q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q16 q18 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) (@Cash.Proof.normNeg _ _ l _ _ (@Cash.Proof.normAtom _ _ l) (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q19
   have q21 := Cash.Proof.normSub _ _ _ _ _ q15 q20 (@Cash.Proof.aj _ _ _ _)
   let q24 : Tropic.Kit := { K := Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q27 := HB.a (I s)
   let q28 := Tropic.Op.sub q24 q27 l
   let q29 : (Tropic.Basis q24) := { base := 7, env := Tropic.fork q24 0 (fun h => q28) (Tropic.fork q24 1 (fun h => l) fun h => q27) }
   have q31 := @Iff.mp _ (Tropic.Good q24 true true q28) (Tropic.Op.leSub q24 q27 l) (And.left c)
   have q32 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q24 q29 0 q28 7 rfl rfl) q31
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q29 0 q28 7 rfl rfl) _ _ (Tropic.spot_intro q24 q29 1 l 7 rfl rfl) _ _ (Tropic.spot_intro q24 q29 2 q27 7 rfl rfl) (Tropic.Op.subRow q24 q27 l)
   have q37 := fun (q22 : ¬0 < l) => have q26 := (fun (q23 : ¬Tropic.Good q24 true true l) => q22 (@Iff.mpr _ _ (@Tropic.Op.ltNot q24 _ l) q23) :); have q30 := (Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q24 q29 1 l 7 rfl rfl)
     (Classical.byContradiction q26) :); have q33 := (Tropic.Lin.plus q24 q29 true q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q32 :);
     have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q34) _ q33 :);
     (Tropic.Lin.finish q24 q29 true q27 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q35 0 (@Tropic.checked q24 q29 _ 7 rfl rfl)
        (@Iff.mp _ _ (@Tropic.Op.ltNot q24 _ q27) (@HB.a_pos _)) :)
   let q39 := Tropic.Op.sub q24 l r
   let q40 : (Tropic.Basis q24) := { base := 11, env := Tropic.fork q24 1 (Tropic.fork q24 0 (fun h => q28) fun h => l) (Tropic.fork q24 2 (fun h => q27) (Tropic.fork q24 3 (fun h => q39) fun h => r)) }
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q40 0 q28 11 rfl rfl) _ _ (Tropic.spot_intro q24 q40 1 l 11 rfl rfl) _ _ (Tropic.spot_intro q24 q40 2 q27 11 rfl rfl) (Tropic.Op.subRow q24 q27 l)
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q40 3 q39 11 rfl rfl) _ _ (Tropic.spot_intro q24 q40 4 r 11 rfl rfl) _ _ (Tropic.spot_intro q24 q40 1 l 11 rfl rfl) (Tropic.Op.subRow q24 l r)
   have q43 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q49 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q24 q40 0 q28 11 rfl rfl) q31
   have q50 := @Iff.mp _ (Tropic.Good q24 true true q39) (Tropic.Op.leSub q24 l r) (And.left (And.right c))
   have q51 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q24 q40 3 q39 11 rfl rfl) q50
   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q51
   have q54 := fun (q38 : ¬0 < r) => have q46 := (fun (q44 : ¬Tropic.Good q24 true true r) => q38 (@Iff.mpr _ _ (@Tropic.Op.ltNot q24 _ r) q44) :); have q47 := (Tropic.Lin.ofGood q24 q40 true q27 true r (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.spot_intro q24 q40 4 r 11 rfl rfl) (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q47 :);
     (Tropic.Lin.finish q24 q40 true q27 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q24 _ 2 q27 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
        (Tropic.Lin.plus _ _ _ _ _ q48 _ q52) 0 (@Tropic.checked q24 q40 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q24 _ q27) (@HB.a_pos _)) :)
   have q55 := Slot.width (Classical.byContradiction q37) (Classical.byContradiction q54)
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (And.left q55)
   have q57 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q8)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
   have q59 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q17)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
   have q61 := Cash.Proof.mulR _ _ _ _ _ _ q58 q60 (@Cash.Proof.ajs _ _ _ _)
   have q62 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q12)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q62) (@Eq.refl Bool true)
   let q64 := Cash.Proof.pre (t s) 1 q12
   let q65 := Cash.Proof.pre r 1 q64
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q67 := Cash.Proof.pre (t s) 1 q17
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := @Cash.Proof.aj (Obj.El q2) q6 q66 (Cash.Proof.node q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r 1 q8)))
   have q70 := Cash.Proof.hmul _ _ _ _ _ q11 q56 (Cash.Proof.mulR _ _ _ _ _ _ q63 q61 q69)
   have q71 := @Cash.Proof.cLeaf (Obj.El q2) q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) q71
   have q73 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q72 q73
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q59 rfl
   have q77 := Cash.Proof.mulR _ _ _ _ _ _ q75 q76 (@Cash.Proof.ajs _ _ _ _)
   have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q74 q77
   have q79 := @Cash.Proof.preL (Obj.El q2) _ r Cash.Proof.eps q64 q64 1 (@Cash.Proof.epsL (Obj.El q2) q6 q64)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q83 := @Cash.Proof.normMul (Obj.El q2) _ (t s) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q82 (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q81
   have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q83 q80
   have q85 := @Cash.Proof.cLeaf (Obj.El q2) q6 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @Cash.Proof.normNeg (Obj.El q2) _ (r * q4) q66 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q84 q85
   have q87 := Cash.Proof.normSub _ _ _ _ _ q78 q86 (@Cash.Proof.ajs _ _ _ _)
   have q90 := fun (q1 : ¬t s * (r - l) ≤ r * q4) => have q88 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q87 (@Cash.Proof.negLE _ _ _ _ q1) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q70 q88
     (@Cash.Proof.both _ _ q66 _ _ _ _ _ _ q85 (@Cash.Proof.both _ _ q68 _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q67 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z))
     (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q89 :)
   have q92 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q12)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q93
   let q95 := Cash.Proof.pre l 1 q12
   have q96 := @Cash.Proof.cLeaf (Obj.El q2) q6 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q72 (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.normNeg _ _ _ q94 q96) (@Cash.Proof.aj _ _ _ _)
   have q98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q97 (And.right q55)
   have q99 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q99) rfl
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q76 q100 (@Cash.Proof.ajs _ _ _ _)
   have q102 := @Cash.Proof.preL (Obj.El q2) _ (t s) Cash.Proof.eps q95 q95 1 (@Cash.Proof.epsL (Obj.El q2) q6 q95)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
   let q104 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
   let q105 := Cash.Proof.pre (t s) 1 q95
   have q106 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
   have q107 := Cash.Proof.hmul _ _ _ _ _ q11 q98 (Cash.Proof.mulR _ _ _ _ _ _ q101 q103 q106)
   have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q72 (@Cash.Proof.ajs _ _ _ _)) q101
   have q109 := @Cash.Proof.cLeaf (Obj.El q2) q6 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.cLeaf (Obj.El q2) q6 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (t s) _ _ _ 1 q92) (@Eq.refl Bool true)
   let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
   have q114 := @Cash.Proof.normMul (Obj.El q2) _ l q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q82 q113 (@Cash.Proof.normAtom (Obj.El q2) q6 l) q83 q112
   have q115 := @Cash.Proof.aj (Obj.El q2) q6 q113 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q104) q68)
   have q116 := Cash.Proof.normSub _ _ _ _ _ q114 (Cash.Proof.normNeg _ _ _ q108 q111) q115
   have q119 := fun (q91 : ¬l * q4 ≤ t s * (r - l)) => have q117 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q116 (@Cash.Proof.negLE _ _ _ _ q91) :); have q118 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q107 q117
     (@Cash.Proof.both _ _ _ _ q113 _ _ _ _ (@Cash.Proof.cLeaf _ _ q105 _ _ (@Eq.refl Bool true)) q111 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q118 :)
   exact And.intro (Classical.byContradiction q90) (Classical.byContradiction q119))

set_option maxHeartbeats 4000000 in
theorem Cell.ratio (c : s.Cell l r) :
    l * s.nuOn l r ≤ s.muOn l r ∧ s.muOn l r ≤ r * s.nuOn l r := by
  rw [c.nuOn]
  have l0 : 0 < l := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) 1 l 7 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) 0 (Tropic.Op.sub q4 (HB.a (I s)) l) 7 rfl rfl
                         have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.a (I s)) l)) (Tropic.Op.leSub q4 (HB.a (I s)) l) (And.left c)
                         have q11 := Tropic.Lin.ofZero _ _ true (HB.a (I s)) _ (@Tropic.Lin.radd q4 _ _ _ q8 l _ q6 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ l))
                         have q13 := fun (q1 : ¬0 < l) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true l) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ l) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ (HB.a (I s)) _ _ _ q6
                           (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ (HB.a
                           (I s)) _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (HB.a (I s)) l) (Tropic.fork q4 1 (fun h => l) fun h => HB.a (I s)) }) true (HB.a (I s)) true
                                                      (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                      (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ _) (@HB.a_pos _)) :)
                         exact Classical.byContradiction q13)
  have r0 : 0 < r := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 1 r 7 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 0 (Tropic.Op.sub q4 l r) 7 rfl rfl
                         have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 l r)) (Tropic.Op.leSub q4 l r) (And.left (And.right c))
                         have q11 := Tropic.Lin.ofZero _ _ true l _ (@Tropic.Lin.radd q4 _ _ _ q8 r _ q6 l _ (@Tropic.spot_intro q4 _ 2 l 7 rfl rfl) (@Tropic.Op.subRow q4 l r))
                         have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) 2 l 7 rfl rfl
                         have q13 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
                         have q14 := @Iff.mp (0 < l) (¬Tropic.Good q4 true true l) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) l) l0
                         have q16 := fun (q1 : ¬0 < r) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true r) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ r) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _ l _ _ _ q6
                           (Classical.byContradiction q5) :); have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                           (Tropic.Lin.ofGood _ _ _ l _ _ _ q8 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 l r) (Tropic.fork q4 1 (fun h => r) fun h => l) }) true l true (Tropic.Pack.spot
                                                                          (Nat.pow 7 2)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q11 _ q10) 0 q13 q14 :)
                         exact Classical.byContradiction q16)
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := fixed ℝ
                      let q3 := Slot.muOn s l r
                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                      let q7 := Cash.Proof.pre r 1 Cash.Proof.eps
                      have q8 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q8
                      let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q9 (@Cash.Proof.azl (Obj.El q2) q6 q10)
                      have q13 := fun (q4 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q11 q4
                      have q15 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) (@Cash.Proof.normAtom (Obj.El q2) q6 r) (@Cash.Proof.normAtom (Obj.El q2) q6 (r⁻¹))
                      let q16 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                      have q17 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q16)
                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                      have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q15 q18
                      let q20 := Cash.Proof.pre r 1 q16
                      have q21 := @Cash.Proof.cLeaf (Obj.El q2) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.aj _ _ _ _)
                      have q24 := fun (q14 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q14
                      have q25 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 r)
                      have q26 := Or.imp q13 q24 (And.right (And.right (And.right q25)))
                      have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                      have q29 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                      have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q28 q29
                      have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 r0
                      have q32 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q34 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q27 q31 q32)
                      let q35 := Cash.Proof.pre q3 1 Cash.Proof.eps
                      have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 q35) rfl
                      have q37 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q20)
                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q37 rfl
                      let q39 := Cash.Proof.pre q3 1 q20
                      have q40 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                      have q41 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q26 q34) (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q40)
                      let q42 := Cash.Proof.pre (t s) 1 Cash.Proof.eps
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 q42) rfl
                      have q44 := Cash.Proof.preR (t s) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q20)
                      have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                      let q46 := Cash.Proof.pre (t s) 1 q20
                      let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                      have q48 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42) q47
                      have q49 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q26 q34) (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q48)
                      have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q42) rfl
                      have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q46) (@Eq.refl Bool true)
                      have q52 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q42) (Cash.Proof.leaf ⟨1, 0, 0⟩ q46)
                      have q53 := Cash.Proof.heqMul _ _ _ q49 (Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52)
                      let q55 := Cash.Proof.pre l 1 Cash.Proof.eps
                      have q56 := @Cash.Proof.cLeaf (Obj.El q2) q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) q56
                      have q58 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                      have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q57 q58
                      have q61 := fun (q54 : l = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 q54
                      have q63 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) (@Cash.Proof.normAtom (Obj.El q2) q6 l) (@Cash.Proof.normAtom (Obj.El q2) q6 (l⁻¹))
                      let q64 := Cash.Proof.pre l⁻¹ 1 Cash.Proof.eps
                      have q65 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q64)
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                      have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) q63 q66
                      have q68 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre l 1 q64) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) (Cash.Proof.normNeg _ _ _ q67 q68) (@Cash.Proof.aj _ _ _ _)
                      have q71 := fun (q62 : l * l⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q69 q62
                      have q72 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 l)
                      have q73 := Or.imp q61 q71 (And.right (And.right (And.right q72)))
                      have q75 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
                      have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) q28 q75
                      have q77 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 l0
                      have q78 := @Cash.Proof.cLeaf (Obj.El q2) q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q80 := fun (q74 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q74 q77 q78)
                      have q81 := Cash.Proof.preR (t s) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q64)
                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL l _ _ _ 1 q81) rfl
                      have q83 := Cash.Proof.mulL _ _ _ _ _ _ q43 q82 (@Cash.Proof.aj _ _ _ _)
                      have q84 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q73 q80) q83
                      have q85 := @Cash.Proof.cLeaf (Obj.El q2) q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q86 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (r⁻¹)) q85
                      have q87 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                      have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (l⁻¹)) q86 q87
                      have q89 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q16)
                      have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
                      have q91 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q64)
                      have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                      have q93 := Cash.Proof.mulR _ _ _ _ _ _ q90 q92 (@Cash.Proof.aj _ _ _ _)
                      have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q88 q93
                      have q95 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (t s) 1 q16)
                      have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL l _ _ _ 1 q95) rfl
                      have q97 := @Cash.Proof.epsL (Obj.El q2) q6 (Cash.Proof.pre (t s) 1 q64)
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL l _ _ _ 1 q97) rfl
                      let q99 := Cash.Proof.pre l 1 (Cash.Proof.pre (t s) 1 q16)
                      let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                      let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 (Cash.Proof.pre (t s) 1 q64))
                      have q102 := Cash.Proof.mulR _ _ _ _ _ _ q96 q98 (@Cash.Proof.aj (Obj.El q2) q6 q100 q101)
                      have q103 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 l) q94 q102
                      have q104 := @Cash.Proof.cLeaf (Obj.El q2) q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q104
                      have q106 := @Cash.Proof.aj (Obj.El q2) q6 q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                      have q107 := @Cash.Proof.aj (Obj.El q2) q6 q100 (Cash.Proof.node q101 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35))
                      have q108 := Cash.Proof.normSub _ _ _ _ _ q103 q105 (Cash.Proof.left1 _ _ _ _ _ q106 q107)
                      have q112 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q7)
                      have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
                      have q114 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q113
                      have q115 := Cash.Proof.preR l _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q42)
                      have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
                      have q117 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q7)
                      have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                      have q119 := Cash.Proof.mulR _ _ _ _ _ _ q116 q118 (@Cash.Proof.aj _ _ _ _)
                      have q120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 r) q57 (@Cash.Proof.ajs _ _ _ _)) q119
                      have q121 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre l 1 q42) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q122 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (t s) 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q123 := Cash.Proof.both _ _ _ _ _ _ _ q121 q122 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                      have q124 := Cash.Proof.normSub _ _ _ _ _ q114 (Cash.Proof.normNeg _ _ _ q120 q123) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                      have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (And.left (width c))
                      have q127 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                      have q128 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                      have q130 := fun (q126 : 0 < r⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q15 q127 q128) q126
                      have q133 := fun (q131 : r ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q131
                      have q136 := fun (q134 : Cash.Proof.Holds Cash.Proof.Kind.ge q10) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q134 q31 q32)
                      have q137 := Or.resolve_right (Or.imp q130 q133 (And.left (And.right q25))) q136
                      have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q17) rfl
                      have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL l _ _ _ 1 q89) rfl
                      have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q17) rfl
                      let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                      let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                      have q143 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.ajs (Obj.El q2) q6 q141 q142)
                      have q144 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q142 q141) q47
                      have q145 := Cash.Proof.hmul _ _ _ _ _ q125 q137 (Cash.Proof.mulL _ _ _ _ _ _ q143 q138 q144)
                      have q148 := fun (q1 : ¬l * (t s * (l⁻¹ - r⁻¹)) ≤ q3) => have q109 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q108 (@Cash.Proof.negLE _ _ _ q3 q1) :); have q110 := (Cash.Proof.hadd _ _ _ _ _ q84 q109
                        (@Cash.Proof.both _ _ _ _ q100 _ _ _ _ (@Cash.Proof.ajs _ _ _ q100) (@Cash.Proof.right0 _ _ q101 _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q111 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q110 (@Cash.Proof.both _ _ _ _ _ _ q100 _ _ (@Cash.Proof.right1 _ _ q100 _ _ _ q100 (@Cash.Proof.cLeaf _ _ q42 _ _ (@Eq.refl Bool true))
                        (@Cash.Proof.azr _ _ q100)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q100 _)) :); have q146 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q111 q145 (@Cash.Proof.both _ _ q100 _ _ q47 q142 _ _
                        (@Cash.Proof.right1 _ _ q142 q141 q100 _ q142 (@Cash.Proof.cLeaf _ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q142)) (@Cash.Proof.left0 _ _ _ _ q47 _ _ (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true))
                        (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q142 _)) :); have q147 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q146 (@Cash.Proof.both _ _ _ _ q142 _ _ _ _ (@Cash.Proof.cLeaf _ _ q39 _ _
                        (@Eq.refl Bool true)) q104 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q147 :)
                      exact Classical.byContradiction q148)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := fixed ℝ
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
                      let q6 := Cash.Proof.pre l 1 Cash.Proof.eps
                      have q7 := @Cash.Proof.cLeaf (Obj.El q2) q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) q7
                      let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q8 (@Cash.Proof.azl (Obj.El q2) q5 q9)
                      have q12 := fun (q3 : l = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q3
                      have q14 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) (@Cash.Proof.normAtom (Obj.El q2) q5 l) (@Cash.Proof.normAtom (Obj.El q2) q5 (l⁻¹))
                      let q15 := Cash.Proof.pre l⁻¹ 1 Cash.Proof.eps
                      have q16 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q15)
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                      have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) q14 q17
                      let q19 := Cash.Proof.pre l 1 q15
                      have q20 := @Cash.Proof.cLeaf (Obj.El q2) q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q5) (Cash.Proof.normNeg _ _ _ q18 q20) (@Cash.Proof.aj _ _ _ _)
                      have q23 := fun (q13 : l * l⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q21 q13
                      have q24 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 l)
                      have q25 := Or.imp q12 q23 (And.right (And.right (And.right q24)))
                      have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q28 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                      have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) q27 q28
                      have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 l0
                      have q31 := @Cash.Proof.cLeaf (Obj.El q2) q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q33 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q30 q31)
                      let q34 := Cash.Proof.pre r⁻¹ 1 Cash.Proof.eps
                      have q35 := Cash.Proof.preL (l⁻¹) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q34)
                      have q36 := Cash.Proof.preR (t s) _ _ _ 1 (Cash.Proof.preL l _ _ _ 1 q35)
                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r _ _ _ 1 q36) rfl
                      have q38 := Cash.Proof.preB (l⁻¹) _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
                      have q39 := Cash.Proof.preR (t s) _ _ _ 1 (Cash.Proof.preL l _ _ _ 1 q38)
                      have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR r _ _ _ 1 q39) rfl
                      have q41 := Cash.Proof.mulR _ _ _ _ _ _ q37 q40 (@Cash.Proof.aj _ _ _ _)
                      let q42 := Cash.Proof.pre r 1 (Cash.Proof.pre (t s) 1 q34)
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q42) (@Eq.refl Bool true)
                      let q44 := Cash.Proof.pre r 1 (Cash.Proof.pre (t s) 1 q15)
                      have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q44) (@Eq.refl Bool true)
                      let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                      let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                      have q48 := Cash.Proof.mulR _ _ _ _ _ _ q43 q45 (@Cash.Proof.aj (Obj.El q2) q5 q46 q47)
                      let q49 := Cash.Proof.node q46 q47
                      let q50 := Cash.Proof.pre r 1 (Cash.Proof.pre (t s) 1 (Cash.Proof.pre l 1 (Cash.Proof.pre l⁻¹ 1 q34)))
                      let q51 := Cash.Proof.pre r 1 (Cash.Proof.pre (t s) 1 (Cash.Proof.pre l 1 (Cash.Proof.pre l⁻¹ 2 Cash.Proof.eps)))
                      let q52 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
                      have q53 := Cash.Proof.mulL _ _ _ _ _ _ q48 q41 (@Cash.Proof.aj (Obj.El q2) q5 q49 q52)
                      have q54 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q25 q33) q53
                      have q55 := @Cash.Proof.normAtom (Obj.El q2) q5 (Slot.muOn s l r)
                      have q56 := @Cash.Proof.cLeaf (Obj.El q2) q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (r⁻¹)) q56
                      have q58 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                      have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (l⁻¹)) q57 q58
                      have q60 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q15)
                      have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                      have q62 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q34)
                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                      have q64 := Cash.Proof.mulR _ _ _ _ _ _ q61 q63 (@Cash.Proof.ajs _ _ _ _)
                      have q65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (t s)) q59 q64
                      have q66 := @Cash.Proof.epsL (Obj.El q2) q5 (Cash.Proof.pre (t s) 1 q34)
                      have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q66) rfl
                      have q68 := @Cash.Proof.epsL (Obj.El q2) q5 (Cash.Proof.pre (t s) 1 q15)
                      have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q68) rfl
                      let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
                      let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                      have q72 := Cash.Proof.mulR _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj (Obj.El q2) q5 q70 q71)
                      have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q65 q72
                      have q74 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q75 := @Cash.Proof.cLeaf (Obj.El q2) q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q76 := @Cash.Proof.both (Obj.El q2) _ q70 q71 q46 q47 Cash.Proof.z Cash.Proof.z Cash.Proof.z q74 q75 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      let q77 := Cash.Proof.node q70 q71
                      have q78 := @Cash.Proof.normNeg (Obj.El q2) _ (r * (t s * (l⁻¹ - r⁻¹))) q77 q49 q73 q76
                      have q79 := Cash.Proof.normSub _ _ _ _ _ q55 q78 (@Cash.Proof.ajs _ _ _ q49)
                      let q81 := Cash.Proof.pre (t s) 1 Cash.Proof.eps
                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q81) rfl
                      have q83 := Cash.Proof.preR (t s) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q19)
                      have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
                      let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                      let q86 := Cash.Proof.pre (t s) 1 q19
                      let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                      have q88 := Cash.Proof.mulL _ _ _ _ _ _ q82 q84 (@Cash.Proof.aj (Obj.El q2) q5 q85 q87)
                      have q89 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q25 q33) q88
                      have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q81) rfl
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q86) (@Eq.refl Bool true)
                      have q92 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (Cash.Proof.leaf ⟨1, 0, 0⟩ q86)
                      have q93 := Cash.Proof.heqMul _ _ _ q89 (Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q92)
                      have q95 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q6)
                      have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                      have q97 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q81)
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                      have q99 := Cash.Proof.mulR _ _ _ _ _ _ q96 q98 (@Cash.Proof.aj _ _ _ _)
                      have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (t s)) (@Cash.Proof.normSub _ _ r l _ q9 _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q8 (@Cash.Proof.ajs _ _ _ q9)) q99
                      let q101 := Cash.Proof.pre (Slot.muOn s l r) 1 Cash.Proof.eps
                      have q102 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q101)
                      have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                      have q104 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 l) q55 q103
                      have q105 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre l 1 q101) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q106 := Cash.Proof.normSub _ _ _ _ _ q100 (Cash.Proof.normNeg _ _ _ q104 q105) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                      have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (And.right (width c))
                      have q109 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q110 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                      have q112 := fun (q108 : 0 < l⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q109 q110) q108
                      have q115 := fun (q113 : l ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 q113
                      have q118 := fun (q116 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q116 q30 q31)
                      have q119 := Or.resolve_right (Or.imp q112 q115 (And.left (And.right q24))) q118
                      have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q16) rfl
                      have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL _ _ l q101 q15 _ 1 (@Cash.Proof.preR _ _ _ q101 _ q101 1 (@Cash.Proof.epsR _ _ q101))) rfl
                      let q122 := Cash.Proof.pre l 1 (Cash.Proof.pre l⁻¹ 1 q101)
                      let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
                      have q124 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj (Obj.El q2) q5 q87 q123)
                      have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 q60) rfl
                      have q126 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.node q87 q123) q71
                      have q127 := Cash.Proof.hmul _ _ _ _ _ q107 q119 (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126)
                      let q129 := Cash.Proof.pre r 1 Cash.Proof.eps
                      have q130 := @Cash.Proof.cLeaf (Obj.El q2) q5 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q130
                      have q132 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q129)
                      have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q131 q132
                      have q135 := fun (q128 : r = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q133 q128
                      have q137 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre r 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q138 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) (@Cash.Proof.normAtom (Obj.El q2) q5 r) (@Cash.Proof.normAtom (Obj.El q2) q5 (r⁻¹))
                      have q139 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q5 q34)
                      have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 rfl
                      have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q138 q140
                      have q142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q5) (Cash.Proof.normNeg _ _ _ q141 q137) (@Cash.Proof.aj _ _ _ _)
                      have q144 := fun (q136 : r * r⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q142 q136
                      have q145 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 r)
                      have q146 := Or.imp q135 q144 (And.right (And.right (And.right q145)))
                      have q148 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129)
                      have q149 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 r) q27 q148
                      have q150 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q149 r0
                      have q151 := @Cash.Proof.cLeaf (Obj.El q2) q5 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q153 := fun (q147 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q129)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q147 q150 q151)
                      have q154 := Cash.Proof.preR (t s) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q5 q34)
                      have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL r _ _ _ 1 q154) rfl
                      have q156 := Cash.Proof.mulL _ _ _ _ _ _ q82 q155 (@Cash.Proof.ajs (Obj.El q2) q5 q85 q70)
                      have q157 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q146 q153) q156
                      have q158 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q127 q157 (@Cash.Proof.left0 _ _ q71 _ _ _ _ (@Cash.Proof.right0 _ _ q70 q85 q71 q77 _ (@Cash.Proof.ajs _ _ q71 q70) (@Cash.Proof.aj _ _ q77 q85))
                        (@Cash.Proof.aj _ _ _ _))
                      have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL _ _ l q15 q101 _ 1 (@Cash.Proof.preL _ _ _ _ q101 q101 1 (@Cash.Proof.epsL (Obj.El q2) q5 q101))) rfl
                      have q160 := @Cash.Proof.mulR (Obj.El q2) _ q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ q101) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q52 q123 (Cash.Proof.node q123 q52) q41 q159 (@Cash.Proof.ajs (Obj.El q2) q5 q52 q123)
                      have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q101) rfl
                      have q162 := Cash.Proof.mulR _ _ _ _ _ _ q48 q161 (@Cash.Proof.aj _ _ q49 _)
                      have q163 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ q101)) (Cash.Proof.node q123 q52)
                      have q164 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q25 q33) (Cash.Proof.mulL _ _ _ _ _ _ q162 q160 q163)
                      have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q42) (@Eq.refl Bool true)
                      have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q44) (@Eq.refl Bool true)
                      have q167 := @Cash.Proof.mulL (Obj.El q2) _ q46 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q71 q77 q165 q166 (@Cash.Proof.aj (Obj.El q2) q5 q70 q71)
                      have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q101) rfl
                      let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                      have q170 := Cash.Proof.mulL _ _ _ _ _ _ q167 q168 (@Cash.Proof.aj (Obj.El q2) q5 q77 q169)
                      have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q122) (@Eq.refl Bool true)
                      have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q50) (@Eq.refl Bool true)
                      have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q51) (@Eq.refl Bool true)
                      let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                      let q175 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                      have q176 := Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj (Obj.El q2) q5 q174 q175)
                      let q177 := Cash.Proof.node q174 q175
                      have q178 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q177
                      have q179 := Cash.Proof.mulL _ _ _ _ _ _ q170 (Cash.Proof.mulL _ _ _ _ _ _ q171 q176 q178) (@Cash.Proof.aj _ _ _ _)
                      have q180 := @Cash.Proof.aLeaf (Obj.El q2) q5 q42 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q181 := @Cash.Proof.aLeaf (Obj.El q2) q5 q44 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q182 := Cash.Proof.leaf ⟨0, 2, 0⟩ q42
                      let q183 := Cash.Proof.leaf ⟨2, 0, 0⟩ q44
                      have q184 := Cash.Proof.both _ _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj (Obj.El q2) q5 q182 q183)
                      let q185 := Cash.Proof.node q182 q183
                      let q186 := Cash.Proof.node q169 q85
                      have q187 := Cash.Proof.both _ _ _ _ _ _ _ q184 (@Cash.Proof.ajs (Obj.El q2) q5 q85 q169) (@Cash.Proof.aj (Obj.El q2) q5 q185 q186)
                      have q188 := @Cash.Proof.cLeaf (Obj.El q2) q5 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q189 := @Cash.Proof.left1 (Obj.El q2) _ q87 q123 (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) Cash.Proof.z q87 q188 (@Cash.Proof.azr (Obj.El q2) q5 q87)
                      have q190 := Cash.Proof.right0 _ _ _ _ _ q189 (@Cash.Proof.aj (Obj.El q2) q5 q87 q177)
                      have q191 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q185 q186) (Cash.Proof.node q87 q177)
                      have q192 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q158 (Cash.Proof.heqMul _ _ _ q164 q179) (Cash.Proof.both _ _ _ _ _ _ _ q187 q190 q191)
                      have q193 := @Cash.Proof.aLeaf (Obj.El q2) q5 q42 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q194 := @Cash.Proof.aLeaf (Obj.El q2) q5 q44 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q195 := @Cash.Proof.both (Obj.El q2) _ q46 q47 q182 q183 q70 q71 q77 q193 q194 (@Cash.Proof.aj (Obj.El q2) q5 q70 q71)
                      have q196 := @Cash.Proof.cLeaf (Obj.El q2) q5 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q197 := @Cash.Proof.cLeaf (Obj.El q2) q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q198 := Cash.Proof.both _ _ _ _ _ _ _ q196 q197 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q199 := Cash.Proof.both _ _ _ _ _ _ _ q195 q198 (@Cash.Proof.azr (Obj.El q2) q5 q77)
                      have q200 := @Cash.Proof.cLeaf (Obj.El q2) q5 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q201 := @Cash.Proof.right0 (Obj.El q2) _ q87 q177 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) Cash.Proof.z q177 q200 (@Cash.Proof.azl (Obj.El q2) q5 q177)
                      have q202 := Cash.Proof.both _ _ _ _ _ _ _ q199 q201 (@Cash.Proof.aj (Obj.El q2) q5 q77 q177)
                      have q204 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q205 := @Cash.Proof.cLeaf (Obj.El q2) q5 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q206 := Cash.Proof.both _ _ _ _ _ _ _ q204 q205 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q207 := @Cash.Proof.cLeaf (Obj.El q2) q5 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q208 := @Cash.Proof.cLeaf (Obj.El q2) q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q209 := Cash.Proof.both _ _ _ _ _ _ _ q207 q208 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q210 := Cash.Proof.both _ _ _ _ _ _ _ q206 q209 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
                      have q212 := fun (q1 : ¬Slot.muOn s l r ≤ r * (t s * (l⁻¹ - r⁻¹))) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q79 (@Cash.Proof.negLE _ _ _ _ q1) :); have q94 := (Cash.Proof.hadd _ _ _ _ _ q80 q93
                        (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q49 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q49 _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q203 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q94 q192 q202 :); have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q54 q203 q210 :); (Cash.Proof.hfalse q211 :)
                      exact Classical.byContradiction q212))

theorem Cell.mu_le (c : s.Cell l r) : s.muOn l r ≤ (s.t/s.a) * (r-l) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
   have q5 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q5) rfl
   have q7 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre l 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q7) rfl
   have q9 := Cash.Proof.mulR _ _ _ _ _ _ q6 q8 (@Cash.Proof.aj _ _ _ _)
   have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (t s)) (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom _ _ r) (@Cash.Proof.normNeg _ _ l _ _ (@Cash.Proof.normAtom _ _ l)
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q9
   have q11 := @Cash.Proof.normAtom (Obj.El q2) q4 (Slot.muOn s l r)
   let q12 := Cash.Proof.pre (Slot.muOn s l r) 1 Cash.Proof.eps
   have q13 := Cash.Proof.preL l _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 l) q11 q14
   have q16 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre l 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ q10 (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.aj _ _ _ _)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.right (width c))
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   let q20 := Cash.Proof.pre (a s) 1 Cash.Proof.eps
   have q21 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a s)) q19 q21
   have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (a_pos s)
   let q24 := (a s)⁻¹
   have q25 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre q24 1 Cash.Proof.eps)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (t s) _ _ _ 1 q25) rfl
   have q27 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (t s)) (@Cash.Proof.normAtom (Obj.El q2) q4 q24) q26
   have q28 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q4 (t s) (a s)) q27
   have q29 := Cash.Proof.preL (t s) _ _ _ 1 (Cash.Proof.preL q24 _ _ _ 1 q5)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.preL (t s) _ _ _ 1 (Cash.Proof.preL q24 _ _ _ 1 q7)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
   let q33 := Cash.Proof.pre q24 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
   let q34 := Cash.Proof.pre (t s) 1 q33
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q36 := Cash.Proof.pre q24 1 (Cash.Proof.pre l 1 Cash.Proof.eps)
   let q37 := Cash.Proof.pre (t s) 1 q36
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q30 q32 (@Cash.Proof.aj (Obj.El q2) q4 q35 q38)
   have q40 := Cash.Proof.normMul _ _ _ _ _ q28 (@Cash.Proof.normSub _ _ r l _ _ _ (@Cash.Proof.normAtom _ _ r) (@Cash.Proof.normNeg _ _ l _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 l) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
     (@Cash.Proof.aj _ _ _ _)) q39
   have q41 := @Cash.Proof.cLeaf (Obj.El q2) q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf (Obj.El q2) q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @Cash.Proof.both (Obj.El q2) _ q35 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q44 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q40 q43) (@Cash.Proof.aj _ _ _ _)
   have q46 := Cash.Proof.preL (a s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q33)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (t s) _ _ _ 1 q46) (@Eq.refl Bool true)
   have q48 := Cash.Proof.preL (a s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q36)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (t s) _ _ _ 1 q48) (@Eq.refl Bool true)
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ q47 q49 (@Cash.Proof.ajs _ _ _ _)
   have q51 := Cash.Proof.preL (a s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q12)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   let q53 := Cash.Proof.pre (a s) 1 q12
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre (a s) 1 q36)
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   let q57 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre (a s) 1 q33)
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   let q59 := Cash.Proof.node q56 q58
   have q60 := Cash.Proof.mulR _ _ _ _ _ _ q52 q50 (@Cash.Proof.ajs (Obj.El q2) q4 q54 q59)
   have q61 := @Cash.Proof.cLeaf (Obj.El q2) q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a s)) q61
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q64 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps)) q63
   have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 l) q62 q64
   have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (And.left c)
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q11 q19 (@Cash.Proof.azr _ _ _)) (muOn_nonneg s (And.left (And.right c)))
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 q12)
   have q71 := Cash.Proof.mulL _ _ _ _ _ _ q68 q14 (@Cash.Proof.aj (Obj.El q2) q4 q69 q70)
   have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) q62 (@Cash.Proof.azl (Obj.El q2) q4 q63)
   have q75 := fun (q72 : a s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q73 q72
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (a s) _ _ _ 1 q25) rfl
   have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (a s)) (@Cash.Proof.normAtom (Obj.El q2) q4 q24) q77
   have q79 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (a s) 1 (Cash.Proof.pre q24 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q4) (Cash.Proof.normNeg _ _ _ q78 q79) (@Cash.Proof.aj _ _ _ _)
   have q82 := fun (q76 : a s * q24 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q76
   have q83 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q4 (a s))
   have q84 := Or.imp q75 q82 (And.right (And.right (And.right q83)))
   have q86 := @Cash.Proof.cLeaf (Obj.El q2) q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := fun (q85 : Cash.Proof.Holds Cash.Proof.Kind.eq q63) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q85 q23 q86)
   have q89 := Cash.Proof.preL (a s) _ _ _ 1 (Cash.Proof.preL q24 _ _ _ 1 q5)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (t s) _ _ _ 1 q89) (@Eq.refl Bool true)
   have q91 := Cash.Proof.preL (a s) _ _ _ 1 (Cash.Proof.preL q24 _ _ _ 1 q7)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (t s) _ _ _ 1 q91) (@Eq.refl Bool true)
   have q93 := Cash.Proof.mulR _ _ _ _ _ _ q90 q92 (@Cash.Proof.ajs (Obj.El q2) q4 q58 q56)
   let q94 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 q94) rfl
   let q96 := Cash.Proof.pre (t s) 1 (Cash.Proof.pre l 1 Cash.Proof.eps)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 q96) rfl
   have q98 := Cash.Proof.mulR _ _ _ _ _ _ q95 q97 (@Cash.Proof.aj _ _ _ _)
   have q99 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q94) (Cash.Proof.leaf ⟨0, 1, 0⟩ q96)) q59
   have q100 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q84 q88) (Cash.Proof.mulL _ _ _ _ _ _ q98 q93 q99)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q55) (@Eq.refl Bool true)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q57) (@Eq.refl Bool true)
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj (Obj.El q2) q4 q103 q104)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q94) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q96) rfl
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj _ _ _ _)
   let q109 := Cash.Proof.node q103 q104
   let q110 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q94) (Cash.Proof.leaf ⟨1, 0, 0⟩ q96)
   have q111 := Cash.Proof.mulL _ _ _ _ _ _ q105 q108 (@Cash.Proof.aj (Obj.El q2) q4 q109 q110)
   have q112 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q66 q67 q71) (Cash.Proof.heqMul _ _ _ q100 q111) (@Cash.Proof.left0 _ _ q69 q70 _ _ _ (@Cash.Proof.right0 _ _ q109 q110 q69 _ _
     (@Cash.Proof.ajs _ _ q69 q109) (@Cash.Proof.aj _ _ _ q110)) (@Cash.Proof.aj _ _ _ q70))
   have q113 := @Cash.Proof.cLeaf (Obj.El q2) q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.cLeaf (Obj.El q2) q4 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q115 := @Cash.Proof.both (Obj.El q2) _ q56 q58 q103 q104 Cash.Proof.z Cash.Proof.z Cash.Proof.z q113 q114 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q116 := @Cash.Proof.cLeaf (Obj.El q2) q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := @Cash.Proof.both (Obj.El q2) _ q59 q54 q109 q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q118 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.node q109 q69) q110 (Cash.Proof.node q59 q54) Cash.Proof.z q110 q117 (@Cash.Proof.azl (Obj.El q2) q4 q110)
   have q119 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.node (Cash.Proof.node q109 q69) q110) q70 (Cash.Proof.node q59 q54) q110 (Cash.Proof.node q110 q70) q118 (@Cash.Proof.aj (Obj.El q2) q4 q110 q70)
   have q122 := fun (q1 : ¬Slot.muOn s l r ≤ t s / a s * (r - l)) => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.negLE _ _ _ q1) :); have q120 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q23 q45 q60) q112 q119 :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q120 (@Cash.Proof.both _ _ _ _ q110 q70 _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q94 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q96 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q121 :)
   exact Classical.byContradiction q122)

theorem abs_muOn (s : Slot) (l r : ℝˢ) : |s.muOn l r| ≤ s.mu := by
  have bounds (x : ℝˢ) :
      hlog s.a ≤ hlog (s.clip x) ∧ hlog (s.clip x) ≤ hlog s.b := by
    have p := s.a_pos
    have h := s.clip_bounds x
    (suffices q0 : ∀ (s : Stamp), 0 < s.a → ∀ (x : ℝ), s.a ≤ min s.b (max s.a x) ∧ min s.b (max s.a x) ≤ s.b → Real.log s.a ≤ Real.log (min s.b (max s.a x)) ∧ Real.log (min s.b (max s.a x)) ≤ Real.log s.b from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q19 := @instMinHy._proof_1 ℝ Real.instMin (b s) (max (a s) x)
        let q24 := clip s x
        have q60 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q58 := (fun (q2 : ShelfModel.Sample → Stamp)
          (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q6 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q8 :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a s) _ (fun i => (q2 i).a) q5 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q57 := (fun (q12 : Reidx q1)
          (q13 : ∀ (i : ShelfModel.Sample), 0 < (q2 (q12.run i)).a) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 (q12.run i)).toBand) (@Transfer.Prog.models_empty q12.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ s q2 q3 q12))) :);
          have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a s) _ (fun i => (q2 (q12.run i)).a) (@Transfer.Prog.models_empty q12.stage) q17 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b s) _ (fun i => (q2 (q12.run i)).b) (@Transfer.Prog.models_empty q12.stage) q20 :);
          have q55 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q12.stage x q14) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (a s) x) _ (@Transfer.Prog.models_push _ _ _ q4 _ x _ q14 q18 q15) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (max (a s) x) _ (fun i => max (q2 (q12.run i)).a (q14 i)) q21 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => min (q2 (q12.run i)).b
          (max (q2 (q12.run i)).a (q14 i))) q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _
          (fun i => min (q2 (q12.run i)).b (max (q2 (q12.run i)).a (q14 i))) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b s) _
          (fun i => (q2 (q12.run i)).b) q27 q20 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q53 := (fun (q30 : Reidx q12.stage) (q31 : ∀ (i : ShelfModel.Sample), (q2 (q12.run (q30.run i))).a ≤ min
          (q2 (q12.run (q30.run i))).b (max (q2 (q12.run (q30.run i))).a (q14 (q30.run i))) ∧ min (q2 (q12.run (q30.run i))).b (max (q2 (q12.run (q30.run i))).a (q14 (q30.run i))) ≤ (q2 (q12.run (q30.run i))).b) =>
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q2 (q12.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q12) q30) :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 (q12.run (q30.run i))).toBand)
          (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a s) _ (fun i => (q2 (q12.run
          (q30.run i))).a) (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (a s)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (a s)) _ (fun i =>
          Real.log (q2 (q12.run (q30.run i))).a) (@Transfer.Prog.models_empty q30.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b s) _ (fun i => (q2 (q12.run (q30.run i))).b)
          (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (HB.b._proof_1 (I s)) _ q34) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax (a s) x) _
          (@Transfer.Prog.models_push _ _ _ q4 _ x _ _ q36 (@Rep.reidx _ q4 _ x q14 q15 q30)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (max (a s) x) _ (fun i => max (q2 (q12.run (q30.run i))).a (q14
          (q30.run i))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => min (q2 (q12.run (q30.run i))).b (max (q2 (q12.run (q30.run i))).a (q14 (q30.run i)))) (@Transfer.Prog.models_empty q30.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q41) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q24) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q24) _ (fun i => Real.log (min (q2
          (q12.run (q30.run i))).b (max (q2 (q12.run (q30.run i))).a (q14 (q30.run i))))) q38 q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
          (b s)) _ q39 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q24) _ (fun i => Real.log (min (q2 (q12.run (q30.run i))).b (max (q2 (q12.run (q30.run i))).a (q14 (q30.run i)))))
          (@Transfer.Prog.models_empty q30.stage) q43 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (b s)) _ (fun i => Real.log (q2 (q12.run (q30.run i))).b) q47 q46 :); have q49 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 _ (q13 (q30.run q50)) _ (q31 q50) :); have q52 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q45 q49) q51 :);
          (Transfer.doneBase q30.stage _ q52 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q26 q29) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q55 :) :);
          (Transfer.dischargeProof _ _ _ p _ q11 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q58 :)
        exact Transfer.doneClose _ _ q60); clear s x p h; intro s p x h)
    exact ⟨Real.log_le_log p h.1, Real.log_le_log (p.trans_le h.1) h.2⟩
  rw [← muOn_full,muOn,muOn,s.full.clip_left,s.full.clip_right]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := t s * (hlog (clip s r) - hlog (clip s l))
   let q4 := |q3|
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q8 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (t s) 1 Cash.Proof.eps))
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q7 q8
   have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (t_pos s)
   have q11 := @Cash.Proof.normAtom (Obj.El q2) q6 (hlog (clip s l))
   let q12 := Cash.Proof.pre (hlog (a s)) 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf (Obj.El q2) q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog (a s))) q13
   let q15 := Cash.Proof.pre (hlog (clip s l)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q14 q16) (And.left (bounds l))
   have q18 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q12)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   have q20 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q15)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   let q22 := Cash.Proof.pre (t s) 1 q12
   let q23 := Cash.Proof.pre (t s) 1 q15
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q25 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) q24
   have q26 := Cash.Proof.hmul _ _ _ _ _ q10 q17 (Cash.Proof.mulR _ _ _ _ _ _ q19 q21 q25)
   have q27 := @Cash.Proof.normAtom (Obj.El q2) q6 (hlog (clip s r))
   let q28 := Cash.Proof.pre (hlog (clip s r)) 1 Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf (Obj.El q2) q6 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.pre (hlog (b s)) 1 Cash.Proof.eps
   have q31 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog (b s))) (Cash.Proof.normNeg _ _ _ q27 q29) q31
   have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (And.right (bounds r))
   have q34 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q28)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   have q36 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q30)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q38 := Cash.Proof.pre (t s) 1 q28
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   have q40 := @Cash.Proof.aj (Obj.El q2) q6 q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (t s) 1 q30))
   have q41 := Cash.Proof.hmul _ _ _ _ _ q10 q33 (Cash.Proof.mulR _ _ _ _ _ _ q35 q37 q40)
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog (b s))) q14 (@Cash.Proof.ajs _ _ _ _))
     (@Cash.Proof.mulR _ _ _ _ _ _ _ _ q19 q37 (@Cash.Proof.ajs _ _ _ _))
   have q43 := @Cash.Proof.cLeaf (Obj.El q2) q6 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (t s) 1 q30) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q44 q43 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4) (Cash.Proof.normNeg _ _ _ q42 q45) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   let q50 := |q3|
   have q51 := @Cash.Proof.cLeaf (Obj.El q2) q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q53 := Cash.Proof.normSub _ _ _ _ _ q27 (Cash.Proof.normNeg _ _ _ q11 q51) q52
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q58 := Cash.Proof.mulR _ _ _ _ _ _ q54 q55 (@Cash.Proof.ajs (Obj.El q2) q6 q56 q57)
   have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (t s)) q53 q58
   let q60 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q61 := @Cash.Proof.cLeaf (Obj.El q2) q6 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q61
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
   have q64 := @Cash.Proof.aj (Obj.El q2) q6 q57 (Cash.Proof.node q56 q63)
   have q65 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q56 q63) q64
   have q67 := fun (q49 : q50 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q59 q62 q65) q49
   have q69 := @Cash.Proof.cLeaf (Obj.El q2) q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf (Obj.El q2) q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.both (Obj.El q2) _ q57 q56 q24 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
   have q72 := @Cash.Proof.normNeg (Obj.El q2) _ q3 (Cash.Proof.node q57 q56) (Cash.Proof.node q24 q39) q59 q71
   let q73 := Cash.Proof.node q39 q63
   have q74 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q39 q63) (@Cash.Proof.aj (Obj.El q2) q6 q24 q73)
   have q76 := fun (q68 : q50 = -q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q72 q62 q74) q68
   have q77 := And.right (@Cash.Rules.abs_rule (Obj.El q2) q6 q3)
   have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog (b s))) (Cash.Proof.normNeg _ _ _ q11 q51) (@Cash.Proof.aj _ _ _ _)) (And.right (bounds l))
   have q80 := Cash.Proof.hmul _ _ _ _ _ q10 q79 (@Cash.Proof.mulR _ _ _ _ _ _ q57 _ q37 q55 (@Cash.Proof.ajs _ _ _ q57))
   have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q27 q14 (@Cash.Proof.ajs _ _ _ _)) (And.left (bounds r))
   have q83 := Cash.Proof.hmul _ _ _ _ _ q10 q82 (@Cash.Proof.mulR _ _ _ _ _ _ q56 _ q19 q54 (@Cash.Proof.ajs _ _ _ q56))
   have q84 := @Cash.Proof.cLeaf (Obj.El q2) q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q86 := Cash.Proof.left0 _ _ _ _ _ q84 (@Cash.Proof.azl (Obj.El q2) q6 q85)
   have q87 := Cash.Proof.right1 _ _ _ _ _ q86 (@Cash.Proof.aj (Obj.El q2) q6 q56 q85)
   have q88 := @Cash.Proof.aj (Obj.El q2) q6 q57 (Cash.Proof.node q56 q85)
   have q93 := @Cash.Proof.cLeaf (Obj.El q2) q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q95 := Cash.Proof.left1 _ _ _ _ _ q61 (@Cash.Proof.azr (Obj.El q2) q6 q94)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q93 q95 (@Cash.Proof.azl (Obj.El q2) q6 q94)
   have q97 := Cash.Proof.right1 _ _ _ _ _ q96 (@Cash.Proof.aj (Obj.El q2) q6 q57 q94)
   have q100 := fun (q1 : ¬q4 ≤ t s * (hlog (b s) - hlog (a s))) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (@Cash.Proof.negLE _ _ q4 _ q1) :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q41 q47
     (@Cash.Proof.right0 _ _ _ _ _ q39 _ (@Cash.Proof.left1 _ _ q39 _ _ _ q39 q44 (@Cash.Proof.azr _ _ q39)) (@Cash.Proof.aj _ _ q39 _)) :); have q81 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q80 q47 (@Cash.Proof.left1 _ _ q57 _ _ _ _
     (@Cash.Proof.right0 _ _ _ _ _ _ _ q44 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q57 _)) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q83 (Cash.Proof.left1 _ _ _ _ _ q87 q88) :); have q91 := (fun
     (q78 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q24 q73)) => have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q78 q89 (@Cash.Proof.both _ _ q24 q73 q57 _ _ _ _ (@Cash.Proof.cLeaf _ _ q23 _ _ rfl)
     (@Cash.Proof.both _ _ q39 q63 q56 q85 _ _ _ (@Cash.Proof.cLeaf _ _ q38 _ _ rfl) (@Cash.Proof.cLeaf _ _ q60 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q90 :) :); have q92 := (Or.resolve_right (Or.imp q67 q76 (And.right (And.right q77))) q91 :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q48 q92 q97 :);
     have q99 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q98 (@Cash.Proof.both _ _ q24 _ q57 q94 _ _ _ (@Cash.Proof.cLeaf _ _ q23 _ _ rfl) q43 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q99 :)
   exact Classical.byContradiction q100)

set_option maxHeartbeats 4000000 in
theorem abs_nuOn (s : Slot) (l r : ℝˢ) : |s.nuOn l r| ≤ s.nu := by
  have bounds (x : ℝˢ) :
      s.b⁻¹ ≤ (s.clip x)⁻¹ ∧ (s.clip x)⁻¹ ≤ s.a⁻¹ := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        let q3 := clip s x
                        let q4 := q3⁻¹
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                        let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
                        have q8 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q8
                        let q10 := Cash.Proof.pre (b s)⁻¹ 1 Cash.Proof.eps
                        have q11 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 ((b s)⁻¹)) q9 q11
                        have q14 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q14
                        let q16 := Cash.Proof.pre (b s) 1 Cash.Proof.eps
                        let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                        have q18 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q17
                        have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b s)) q15 q18
                        have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.right (clip_bounds s x))
                        have q21 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (a s) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) q21
                        have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q22 (@Cash.Proof.aj _ _ _ _)
                        have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (And.left (clip_bounds s x))
                        have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                        have q26 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a s) 1 Cash.Proof.eps))
                        have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) q25 q26
                        have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (a_pos s)
                        have q29 := Cash.Proof.hadd _ _ _ _ _ q24 q28 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                        have q30 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q29 (@Cash.Proof.left1 _ _ _ q17 _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                        have q31 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q16)
                        have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                        have q33 := Cash.Proof.preR (b s) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q10)
                        have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                        let q35 := Cash.Proof.pre q4 1 q16
                        have q36 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (b s) 1 q10))
                        have q40 := fun (q38 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.invOther _ _ q3 q3 _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom
                          (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 q4)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q38
                        have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q15 (@Cash.Proof.azl (Obj.El q2) q6 q17)
                        have q44 := fun (q41 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 q41
                        have q45 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 q3)
                        have q48 := fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.ge q17) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q17 _ _ q46 q29 (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                        have q49 := Or.resolve_right (Or.imp q40 q44 (And.left (And.right q45))) q48
                        have q50 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q16)
                        have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                        have q52 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q7)
                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
                        let q54 := Cash.Proof.pre q3 1 q7
                        let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                        have q56 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q55
                        have q57 := Cash.Proof.hmul _ _ _ _ _ q20 q49 (Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q56)
                        have q60 := fun (q58 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q42 q58
                        have q62 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q55
                        have q63 := @Cash.Proof.cLeaf (Obj.El q2) q6 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                        have q65 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 q4)
                        have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q65 q64
                        have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) (Cash.Proof.normNeg _ _ _ q66 q63) q62
                        have q69 := fun (q61 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 q61
                        have q70 := Or.imp q60 q69 (And.right (And.right (And.right q45)))
                        have q73 := fun (q71 : Cash.Proof.Holds Cash.Proof.Kind.eq q17) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ q17 _ _ q71 q29 (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                        have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
                        have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q54) (@Eq.refl Bool true)
                        have q76 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                        have q77 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q70 q73) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
                        have q79 := @Cash.Proof.cLeaf (Obj.El q2) q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b s)) q79
                        have q81 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                        have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q80 q81
                        have q84 := fun (q78 : b s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q78
                        have q86 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b s)) (@Cash.Proof.normAtom (Obj.El q2) q6 (b s)) (@Cash.Proof.normAtom (Obj.El q2) q6 ((b s)⁻¹))
                        have q87 := Cash.Proof.preL (b s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q10)
                        have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                        have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (b s)) q86 q88
                        have q90 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (b s) 1 q10) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) (Cash.Proof.normNeg _ _ _ q89 q90) (@Cash.Proof.aj _ _ _ _)
                        have q93 := fun (q85 : b s * (b s)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q91 q85
                        have q94 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 (b s))
                        have q95 := Or.imp q84 q93 (And.right (And.right (And.right q94)))
                        have q97 := @Cash.Proof.cLeaf (Obj.El q2) q6 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q99 := fun (q96 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) => have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q96 q30 q97 :); (Cash.Proof.hfalse q98 :)
                        have q100 := Cash.Proof.hadd _ _ _ _ _ q77 (Or.resolve_left q95 q99) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.azl _ _ _))
                        have q101 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q57 q100 (@Cash.Proof.left1 _ _ _ q55 _ _ _ (@Cash.Proof.right0 _ _ _ _ q55 _ _ (@Cash.Proof.cLeaf _ _ q54 _ _ (@Eq.refl Bool true))
                          (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _))
                        have q103 := fun (q1 : ¬(b s)⁻¹ ≤ q4) => have q13 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q37 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q13 q30
                          (Cash.Proof.mulL _ _ _ _ _ _ q32 q34 q36) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q37 q101 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q35 _ _
                          (@Eq.refl Bool true)) q90 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q102 :)
                        exact Classical.byContradiction q103)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        let q3 := clip s x
                        let q4 := (a s)⁻¹
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                        let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
                        have q8 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q4) q8
                        let q10 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                        have q11 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (q3⁻¹)) q9 q11
                        let q14 := Cash.Proof.pre (a s) 1 Cash.Proof.eps
                        have q15 := @Cash.Proof.cLeaf (Obj.El q2) q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) q15
                        have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q16 (@Cash.Proof.aj _ _ _ _)
                        have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.left (clip_bounds s x))
                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                        have q20 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) q19 q20
                        have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (a_pos s)
                        have q23 := Cash.Proof.hadd _ _ _ _ _ q18 q22 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q14 _ _ rfl) (@Cash.Proof.azr _ _ _))
                        let q24 := Cash.Proof.pre q3 1 Cash.Proof.eps
                        have q25 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q24)
                        have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                        have q27 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q10)
                        have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                        let q29 := Cash.Proof.pre q4 1 q24
                        let q30 := Cash.Proof.pre q3 1 q10
                        have q31 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                        have q35 := fun (q33 : 0 < (a s)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.invOther _ _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s))
                          (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) (@Cash.Proof.normAtom (Obj.El q2) q6 q4)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z))
                          (@Cash.Proof.azr _ _ _)) q33
                        let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                        have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q16 (@Cash.Proof.azl (Obj.El q2) q6 q37)
                        have q40 := fun (q36 : a s ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 q36
                        have q41 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 (a s))
                        have q43 := @Cash.Proof.cLeaf (Obj.El q2) q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q45 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.ge q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q42 q22 q43)
                        have q46 := Or.resolve_right (Or.imp q35 q40 (And.left (And.right q41))) q45
                        have q47 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q6 q24)
                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                        have q49 := Cash.Proof.preL (a s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q7)
                        have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                        let q51 := Cash.Proof.pre (a s) 1 q7
                        let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                        have q53 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) q52
                        have q54 := Cash.Proof.hmul _ _ _ _ _ q18 q46 (Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q53)
                        have q57 := fun (q55 : a s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q55
                        have q59 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q52
                        have q60 := @Cash.Proof.cLeaf (Obj.El q2) q6 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                        have q62 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) (@Cash.Proof.normAtom (Obj.El q2) q6 q4)
                        have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 (a s)) q62 q61
                        have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) (Cash.Proof.normNeg _ _ _ q63 q60) q59
                        have q66 := fun (q58 : a s * (a s)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q64 q58
                        have q67 := Or.imp q57 q66 (And.right (And.right (And.right q41)))
                        have q70 := fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q68 q22 q43)
                        have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
                        have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q6 q51) (@Eq.refl Bool true)
                        have q73 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q51)
                        have q74 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q67 q70) (Cash.Proof.mulL _ _ _ _ _ _ q71 q72 q73)
                        have q76 := @Cash.Proof.cLeaf (Obj.El q2) q6 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q76
                        have q78 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                        have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) q77 q78
                        have q81 := fun (q75 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q75
                        have q83 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q6 q10)
                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                        have q85 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 (q3⁻¹))
                        have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q85 q84
                        have q87 := @Cash.Proof.cLeaf (Obj.El q2) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q88 := @Cash.Proof.normNeg (Obj.El q2) _ (q3 * q3⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q86 q87
                        have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) q88 (@Cash.Proof.aj _ _ _ _)
                        have q91 := fun (q82 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q89 q82
                        have q92 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q6 q3)
                        have q93 := Or.imp q81 q91 (And.right (And.right (And.right q92)))
                        have q96 := fun (q94 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)) => Cash.Proof.hfalse (@Cash.Proof.hadd _ _ _ _ _ _ _ q94 q23 (@Cash.Proof.cLeaf _ _ q24 _ _ (@Eq.refl Bool true)))
                        have q97 := Cash.Proof.hadd _ _ _ _ _ q74 (Or.resolve_left q93 q96) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.azl _ _ _))
                        have q98 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q54 q97 (@Cash.Proof.left1 _ _ _ q52 _ _ _ (@Cash.Proof.right0 _ _ _ _ q52 _ _ (@Cash.Proof.cLeaf _ _ q51 _ _ (@Eq.refl Bool true))
                          (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _))
                        have q100 := fun (q1 : ¬q3⁻¹ ≤ q4) => have q13 := (@Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q13 q23
                          (Cash.Proof.mulL _ _ _ _ _ _ q26 q28 q31) :); have q99 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q32 q98 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q29 _ _
                          (@Eq.refl Bool true)) q87 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q99 :)
                        exact Classical.byContradiction q100))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (t s) 1 Cash.Proof.eps)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (t s)) q5 (@Cash.Proof.azr (Obj.El q2) q4 q6)
   have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (t_pos s)
   have q9 := @Cash.Proof.normAtom (Obj.El q2) q4 ((clip s r)⁻¹)
   let q10 := Cash.Proof.pre (clip s r)⁻¹ 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf (Obj.El q2) q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q12 := Cash.Proof.pre (a s)⁻¹ 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := @Cash.Proof.aj (Obj.El q2) q4 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 ((a s)⁻¹)) (Cash.Proof.normNeg _ _ _ q9 q11) q14
   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (And.right (bounds r))
   have q17 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q12)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q10)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
   let q21 := Cash.Proof.pre (t s) 1 q12
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q23 := Cash.Proof.pre (t s) 1 q10
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q25 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs (Obj.El q2) q4 q22 q24)
   have q26 := @Cash.Proof.normAtom (Obj.El q2) q4 ((clip s l)⁻¹)
   let q27 := Cash.Proof.pre (b s)⁻¹ 1 Cash.Proof.eps
   have q28 := @Cash.Proof.cLeaf (Obj.El q2) q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 ((b s)⁻¹)) q28
   let q30 := Cash.Proof.pre (clip s l)⁻¹ 1 Cash.Proof.eps
   have q31 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q26 q29 q31) (And.left (bounds l))
   have q33 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q30)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.preL (t s) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q4 q27)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := Cash.Proof.pre (t s) 1 q30
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q39 := Cash.Proof.pre (t s) 1 q27
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj (Obj.El q2) q4 q38 q40)
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (t s)) (@Cash.Proof.normSub _ _ _ _ q13 _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 ((a s)⁻¹)) q29 (@Cash.Proof.aj _ _ q13 _))
     (@Cash.Proof.mulR _ _ q13 _ q6 q22 q40 _ q18 q36 (@Cash.Proof.ajs _ _ q22 q40))
   have q43 := @Cash.Proof.cLeaf (Obj.El q2) q4 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf (Obj.El q2) q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q47 := @Cash.Proof.both (Obj.El q2) _ q40 q22 q45 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   let q48 := t s * ((clip s l)⁻¹ - (clip s r)⁻¹)
   let q49 := |q48|
   let q50 := Cash.Proof.pre q49 1 Cash.Proof.eps
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q52 := Cash.Proof.node q51 q45
   have q53 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q51 q45) (@Cash.Proof.aj (Obj.El q2) q4 q52 q46)
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 q49) (Cash.Proof.normNeg _ _ _ q42 q47) q53
   have q56 := @Cash.Proof.right1 (Obj.El q2) _ q51 q45 q40 Cash.Proof.z q51 q43 (@Cash.Proof.azr (Obj.El q2) q4 q51)
   let q57 := Cash.Proof.node q38 q51
   have q58 := @Cash.Proof.left1 (Obj.El q2) _ q38 q40 q52 q51 q57 q56 (@Cash.Proof.aj (Obj.El q2) q4 q38 q51)
   have q59 := Cash.Proof.right0 _ _ _ _ _ q58 (@Cash.Proof.aj (Obj.El q2) q4 q57 q46)
   let q62 := |q48|
   have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (t s)) (@Cash.Proof.normSub _ _ _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q9 q11) (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.mulR _ _ _ _ q6 q24 q38 _ q20 q34
     (@Cash.Proof.ajs _ _ q24 q38))
   have q64 := @Cash.Proof.cLeaf (Obj.El q2) q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q66 := @Cash.Proof.normNeg (Obj.El q2) _ q49 q51 q65 (@Cash.Proof.normAtom (Obj.El q2) q4 q49) q64
   let q67 := Cash.Proof.node q38 q65
   have q68 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q38 q65) (@Cash.Proof.aj (Obj.El q2) q4 q67 q24)
   have q70 := fun (q61 : q62 = q48) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q63 q66 q68) q61
   have q72 := @Cash.Proof.cLeaf (Obj.El q2) q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.cLeaf (Obj.El q2) q4 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q76 := @Cash.Proof.both (Obj.El q2) _ q38 q24 q74 q75 Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q73 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q77 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q74 q65) q75
   have q78 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q4 q74 q65) q77
   have q79 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q63 q76) q66 q78
   have q81 := fun (q71 : q62 = -q48) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q79 q71
   have q82 := And.right (@Cash.Rules.abs_rule (Obj.El q2) q4 q48)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q9 q29 (@Cash.Proof.aj _ _ _ _)) (And.left (bounds r))
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q86 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q6 q75 q40 (Cash.Proof.node q40 q75) q85 q36 (@Cash.Proof.ajs (Obj.El q2) q4 q75 q40)
   have q88 := @Cash.Proof.cLeaf (Obj.El q2) q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 ((a s)⁻¹)) (Cash.Proof.normNeg _ _ _ q26 q88) (@Cash.Proof.aj (Obj.El q2) q4 q13 q89)
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 (And.right (bounds l))
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q93 := @Cash.Proof.mulR (Obj.El q2) _ q13 q89 q6 q22 q74 (Cash.Proof.node q74 q22) q18 q92 (@Cash.Proof.ajs (Obj.El q2) q4 q22 q74)
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q73 q44 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q101 := fun (q1 : ¬|nuOn s l r| ≤ nu s) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (Cash.Proof.negLE _ _ _ q1) :); have q60 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q8 q32 q41) q55 q59 :); have q87 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q84 q86) q55 (@Cash.Proof.both _ _ q40 q75 q52 q46 q51 _ _ q56 (@Cash.Proof.aj _ _ q75 q46)
     (@Cash.Proof.aj _ _ q51 _)) :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q87 (Cash.Proof.hmul _ _ _ _ _ q8 q91 q93) (@Cash.Proof.both _ _ q51 _ q74 q22 _ q75 _ (@Cash.Proof.ajs _ _ q51 q74)
     (@Cash.Proof.left1 _ _ q75 q46 q22 _ q75 (@Cash.Proof.cLeaf _ _ q21 _ _ rfl) (@Cash.Proof.azr _ _ q75)) (@Cash.Proof.aj _ _ _ q75)) :); have q96 := (fun (q83 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q67 q24)) =>
     have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q83 q94 (@Cash.Proof.both _ _ q67 q24 _ q75 _ _ _ (@Cash.Proof.both _ _ q38 q65 q74 q51 _ _ _ q72 (@Cash.Proof.cLeaf _ _ q50 _ _ rfl) (@Cash.Proof.azl
     (Obj.El q2) q4 Cash.Proof.z)) q73 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :) :); have q97 := (Or.resolve_left (Or.imp q70 q81 (And.right (And.right q82))) q96 :);
     have q98 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q60 q97 (@Cash.Proof.both _ _ q57 q46 _ q75 _ _ _ (@Cash.Proof.both _ _ q38 q51 q74 q65 _ _ _ q72 q64 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) (@Cash.Proof.ajs _ _ q46 q75)
     (@Cash.Proof.azl _ _ _)) :); have q100 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q16 q25) q98 q99 :); (Cash.Proof.hfalse q100 :)
   exact Classical.byContradiction q101)

open scoped Classical in
/-- Restrict to a cell of positive width. Outside valid inputs returns s. -/
def trim (s : Slot) (l r : ℝˢ) : Slot :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ) (fun ρ => Stamp) (fun ρ =>
    if h : (delta% (delta% (delta% ρ.1).1).2).a ≤ (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) < (delta% ρ.2) ∧ (delta% ρ.2) ≤ (delta% (delta% (delta% ρ.1).1).2).b then {
     a := (delta% (delta% ρ.1).2), b := (delta% ρ.2), pos := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact LT.lt.trans_le (Band.pos hpb0.fst.fst.snd.toBand)
         (@And.left _ _ hpb1)))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ), ((delta% (delta% (delta% ρ.1).1).2).a ≤ (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) < (delta% ρ.2) ∧ (delta% ρ.2) ≤ (delta% (delta% (delta% ρ.1).1).2).b) → @LT.lt ℝ Real.instPreorder.toLT 0 (delta% (delta% ρ.1).2)) ρ h, lt := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact And.left (@And.right _ _ hpb1)))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ), (delta% (delta% (delta% ρ.1).1).2).a ≤ (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) < (delta% ρ.2) ∧ (delta% ρ.2) ≤ (delta% (delta% (delta% ρ.1).1).2).b → (delta% (delta% ρ.1).2) < (delta% ρ.2)) ρ h, t := (delta% (delta% (delta% ρ.1).1).2).t, t_pos := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Stamp.t_pos hpb0.fst.fst.snd))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ), 0 < (delta% (delta% (delta% ρ.1).1).2).t) ρ, b_le := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q1 (@And.left _ _ hpb1) (by positivity : (@LE.le ℝ _ 0 2))
       exact le_trans (And.right (@And.right _ _ hpb1)) (LE.le.trans
         (Stamp.b_le hpb0.fst.fst.snd) q3)))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) × ℝ), ∀ (h : (delta% (delta% (delta% ρ.1).1).2).a ≤ (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) < (delta% ρ.2) ∧ (delta% ρ.2) ≤ (delta% (delta% (delta% ρ.1).1).2).b), @LE.le ℝ Real.instPreorder.toLE (@Band.b ({ a := (delta% (delta% ρ.1).2), b := (delta% ρ.2), pos := LT.lt.trans_le (delta% (delta% (delta% ρ.1).1).2).pos h.left, lt := h.right.left })) (@HMul.hMul ℝ ℝ ℝ _ 2 (@Band.a ({ a := (delta% (delta% ρ.1).2), b := (delta% ρ.2), pos := LT.lt.trans_le (delta% (delta% (delta% ρ.1).1).2).pos h.left, lt := h.right.left })))) ρ h } else (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) l) r) (fixed Stamp) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q11 := @LT.lt.trans_le ℝ Real.instPreorder 0
       have q12 := @le_trans ℝ Real.instPreorder
       have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q14 := @LE.le.trans ℝ Real.instPreorder
       have q15 := @mul_le_mul_of_nonneg_left ℝ Real.instMul Real.instZero Real.instPreorder 2
       have q16 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
       have q17 := (by positivity : (@LE.le ℝ _ 0 2))
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 l q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ l _ q4 q8 q5 :); have q19 := (fun
         (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 r q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q6 q9 q7 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
         if h : ρ.1.1.2.a ≤ ρ.1.2 ∧ ρ.1.2 < ρ.2 ∧ ρ.2 ≤ ρ.1.1.2.b then { a := ρ.1.2, b := ρ.2, pos := q11 ρ.1.1.2.pos h.left, lt := h.right.left, t := ρ.1.1.2.t, t_pos := ρ.1.1.2.t_pos, b_le := q12 h.right.right (q14 ρ.1.1.2.b_le
         (q15 h.left q17)) } else ρ.1.1.2) _ (fixed Stamp) _ q10 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q19 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q23 :)
       exact Transfer.doneClose _ _ q25))

theorem trim_t (s : Slot) (l r : ℝˢ) : (s.trim l r).t = s.t := by
  (suffices q0 : ∀ (s : Stamp) (l r : ℝ), (if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then { a := l, b := r, pos := trim._proof_1 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, lt := trim._proof_2 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, t := s.t, t_pos := trim._proof_3
                                                                                     ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩, b_le := trim._proof_4 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h } else s).t = s.t from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := @LT.lt.trans_le ℝ Real.instPreorder 0
      have q19 := @le_trans ℝ Real.instPreorder
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q21 := @LE.le.trans ℝ Real.instPreorder
      have q22 := @mul_le_mul_of_nonneg_left ℝ Real.instMul Real.instZero Real.instPreorder 2
      have q23 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
      have q24 := (by positivity : (@LE.le ℝ _ 0 2))
      have q32 := fun (q8 : ShelfModel.Stage) => have q30 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q8 s q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q28 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8 l q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ l _ q11 q15 q12 :); have q26 := (fun
        (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q8 r q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q13 q16 q14 :); have q25 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
        if h : ρ.1.1.2.a ≤ ρ.1.2 ∧ ρ.1.2 < ρ.2 ∧ ρ.2 ≤ ρ.1.1.2.b then { a := ρ.1.2, b := ρ.2, pos := q18 ρ.1.1.2.pos h.left, lt := h.right.left, t := ρ.1.1.2.t, t_pos := ρ.1.1.2.t_pos, b_le := q19 h.right.right (q21 ρ.1.1.2.b_le
        (q22 h.left q24)) } else ρ.1.1.2) _ (fixed Stamp) _ q17 (@Transfer.tr_std q8 Type Stamp) :); (Transfer.doneBase q8 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℝ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stamp) q30 :)
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (t._proof_1 s) _ q36 :); have q44 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 l q4) => have q42 := (fun (q6 : ShelfModel.Sample → ℝ)
        (q7 : Rep q1 r q6) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push q1 _ _ _ _ r _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ l _ q4 (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (trim s l r) _ (fun (i : ShelfModel.Sample) =>
        if h : (q2 i).a ≤ q4 i ∧ q4 i < q6 i ∧ q6 i ≤ (q2 i).b then { a := q4 i, b := q6 i, pos := q18 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                                                        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2).pos h.left, lt := h.right.left, t := (q2 i).t, t_pos := Stamp.t_pos (Sigma.mk
                                                                        (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit
                                                                        (q2 i)) (q4 i)) (q6 i)).1.1.2, b_le := q19 h.right.right (q21 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2) (q22 h.left q24)) } else q2 i) (@Transfer.Prog.models_empty q1) q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (t._proof_1 (trim s l r)) _ q34 :); have q38 := (Transfer.tr_eq _ _ (t (trim s l r)) (t s) _ _ q35 q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q2 q39) (q4 q39) (q6 q39) :);
        (Transfer.doneBase q1 _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q46 :)
      exact Transfer.doneClose _ _ q48); clear s l r; intro s l r)
  split <;> rfl

theorem trim_le (s : Slot) (l r : ℝˢ) : s.trim l r ≤ s := by
  rw [le_def,trim_t,HB.subset]
  refine ⟨?_,le_rfl⟩
  (suffices q0 : ∀ (s : Stamp) (l r : ℝ), s.a ≤ (if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then { a := l, b := r, pos := trim._proof_1 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, lt := trim._proof_2 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, t := s.t, t_pos := trim._proof_3
                                                                                           ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩, b_le := trim._proof_4
                                                                                           ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h } else s).a ∧ (if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then { a := l, b := r, pos := trim._proof_1 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, lt := trim._proof_2 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, t := s.t, t_pos := trim._proof_3 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩, b_le := trim._proof_4 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h } else s).b ≤ s.b from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := I (trim s l r)
      have q24 := @LT.lt.trans_le ℝ Real.instPreorder 0
      have q25 := @le_trans ℝ Real.instPreorder
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q27 := @LE.le.trans ℝ Real.instPreorder
      have q28 := @mul_le_mul_of_nonneg_left ℝ Real.instMul Real.instZero Real.instPreorder 2
      have q29 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
      have q30 := (by positivity : (@LE.le ℝ _ 0 2))
      have q38 := fun (q14 : ShelfModel.Stage) => have q36 := (fun (q15 : ShelfModel.Sample → Stamp) (q16 : Rep q14 s q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q34 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14 l q17) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ l _ q17 q21 q18 :); have q32 := (fun
        (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q14 r q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q19 q22 q20 :); have q31 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
        if h : ρ.1.1.2.a ≤ ρ.1.2 ∧ ρ.1.2 < ρ.2 ∧ ρ.2 ≤ ρ.1.1.2.b then { a := ρ.1.2, b := ρ.2, pos := q24 ρ.1.1.2.pos h.left, lt := h.right.left, t := ρ.1.1.2.t, t_pos := ρ.1.1.2.t_pos, b_le := q25 h.right.right (q27 ρ.1.1.2.b_le
        (q28 h.left q30)) } else ρ.1.1.2) _ (fixed Stamp) _ q23 (@Transfer.tr_std q14 Type Stamp) :); (Transfer.doneBase q14 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℝ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stamp) q36 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q9 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.a (I s)) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q11 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q10 :); have q56 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 l q4) => have q54 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 r q6) =>
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push q1 _ _ _ _ r _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ l _ q4 q8 q5) q7) :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ (trim s l r) _ (fun (i : ShelfModel.Sample) =>
        if h : (q2 i).a ≤ q4 i ∧ q4 i < q6 i ∧ q6 i ≤ (q2 i).b then { a := q4 i, b := q6 i, pos := q24 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                                                        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2).pos h.left, lt := h.right.left, t := (q2 i).t, t_pos := Stamp.t_pos (Sigma.mk
                                                                        (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit
                                                                        (q2 i)) (q4 i)) (q6 i)).1.1.2, b_le := q25 h.right.right (q27 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2) (q28 h.left q30)) } else q2 i) (@Transfer.Prog.models_empty q1) q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 (trim s l r)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q13 _ (fun (i : ShelfModel.Sample) => Stamp.toBand
        (if h : (q2 i).a ≤ q4 i ∧ q4 i < q6 i ∧ q6 i ≤ (q2 i).b then { a := q4 i, b := q6 i, pos := q24 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                                                         (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2).pos h.left, lt := h.right.left, t := (q2 i).t, t_pos := Stamp.t_pos (Sigma.mk
                                                                         (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                                         Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2, b_le := q25 h.right.right (q27 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2) (q28 h.left q30)) } else q2 i)) (@Transfer.Prog.models_empty q1) q41 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q13) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.a q13) _ (fun (i : ShelfModel.Sample) => (Stamp.toBand
        (if h : (q2 i).a ≤ q4 i ∧ q4 i < q6 i ∧ q6 i ≤ (q2 i).b then { a := q4 i, b := q6 i, pos := q24 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                                                         (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2).pos h.left, lt := h.right.left, t := (q2 i).t, t_pos := Stamp.t_pos (Sigma.mk
                                                                         (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                                         Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2, b_le := q25 h.right.right (q27 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2) (q28 h.left q30)) } else q2 i)).a) q12 q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q13) _ q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.b q13) _ (fun (i : ShelfModel.Sample) => (Stamp.toBand
        (if h : (q2 i).a ≤ q4 i ∧ q4 i < q6 i ∧ q6 i ≤ (q2 i).b then { a := q4 i, b := q6 i, pos := q24 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                                                         (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2).pos h.left, lt := h.right.left, t := (q2 i).t, t_pos := Stamp.t_pos (Sigma.mk
                                                                         (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                                         Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2, b_le := q25 h.right.right (q27 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 i)) (q4 i)) (q6 i)).1.1.2) (q28 h.left q30)) } else q2 i)).b) (@Transfer.Prog.models_empty q1) q46 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.b (I s)) _ (fun i => (q2 i).b) q47 q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q52 := (fun
        (q51 : ShelfModel.Sample) => q0 (q2 q51) (q4 q51) (q6 q51) :); have q53 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q45 q50) q52 :); (Transfer.doneBase q1 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q58 :)
      exact Transfer.doneClose _ _ q60); clear s l r; intro s l r)
  split
  · rename_i h; exact ⟨h.1,h.2.2⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem Cell.trim (c : s.Cell l r) (h : l < r) :
    (s.trim l r).a = l ∧ (s.trim l r).b = r := by
  (suffices q0 : ∀ {s : Stamp} {l r : ℝ}, s.a ≤ l ∧ l ≤ r ∧ r ≤ s.b → l < r → (if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then { a := l, b := r, pos := trim._proof_1 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, lt := trim._proof_2
                                                                                                                         ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, t := s.t, t_pos := trim._proof_3 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩, b_le := trim._proof_4
                                                                                                                         ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h } else s).a = l ∧ (if h : s.a ≤ l ∧ l < r ∧ r ≤ s.b then { a := l, b := r, pos := trim._proof_1 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, lt := trim._proof_2 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h, t := s.t, t_pos := trim._proof_3 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩, b_le := trim._proof_4 ⟨⟨⟨PUnit.unit, s⟩, l⟩, r⟩ h } else s).b = r from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stamp
      let q7 := fixed ℝ
      let q32 := Slot.trim s l r
      have q43 := @LT.lt.trans_le ℝ Real.instPreorder 0
      have q44 := @le_trans ℝ Real.instPreorder
      have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q46 := @LE.le.trans ℝ Real.instPreorder
      have q47 := @mul_le_mul_of_nonneg_left ℝ Real.instMul Real.instZero Real.instPreorder 2
      have q48 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
      have q49 := (by positivity : (@LE.le ℝ _ 0 2))
      have q57 := fun (q33 : ShelfModel.Stage) => have q55 := (fun (q34 : ShelfModel.Sample → Stamp) (q35 : Rep q33 s q34) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q4 _ s _ q34 (@Transfer.Prog.models_empty q33) q35 :);
        have q53 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q33 l q36) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ l _ q36 q40 q37 :); have q51 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q33 r q38) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ r _ q38 q41 q39 :); have q50 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
        if h : ρ.1.1.2.a ≤ ρ.1.2 ∧ ρ.1.2 < ρ.2 ∧ ρ.2 ≤ ρ.1.1.2.b then { a := ρ.1.2, b := ρ.2, pos := q43 ρ.1.1.2.pos h.left, lt := h.right.left, t := ρ.1.1.2.t, t_pos := ρ.1.1.2.t_pos, b_le := q44 h.right.right (q46 ρ.1.1.2.b_le
        (q47 h.left q49)) } else ρ.1.1.2) _ q4 _ q42 (@Transfer.tr_std q33 Type Stamp) :); (Transfer.doneBase q33 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type ℝ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q33 Type ℝ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type Stamp) q55 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q4 _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 s) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q11 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I s)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (a s) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q13 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I s)) _ q12 :); have q76 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 l q5) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ l _ q5 q14 q6 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ l _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q74 := (fun (q8 : ShelfModel.Sample → ℝ)
        (q9 : Rep q1 r q8) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ r _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (b s) _ (fun i => (q2 i).b) q17 q18 :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ r _ q8 q21 q9 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :);
        have q24 := (Transfer.tr_and _ _ _ _ q16 (Transfer.tr_and _ _ _ _ q23 q20) :); have q73 := (fun (q25 : Reidx q1) (q26 : ∀ (i : ShelfModel.Sample), (q2 (q25.run i)).a ≤ q5 (q25.run i) ∧ q5 (q25.run i) ≤ q8 (q25.run i) ∧ q8
        (q25.run i) ≤ (q2 (q25.run i)).b) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ l _ (fun i => q5 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q6 q25) :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q7 _ r _ (fun i => q8 (q25.run i)) q27 (Rep.reidx q9 q25) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q28 :); have q72 := (fun (q30 : Reidx q25.stage) (q31 : ∀ (i : ShelfModel.Sample), q5
        (q25.run (q30.run i)) < q8 (q25.run (q30.run i))) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q4 _ s _ (fun i => q2 (q25.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx
        (Rep.reidx q3 q25) q30) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ l _ (fun i => q5 (q25.run (q30.run i))) q58 (Rep.reidx (Rep.reidx q6 q25) q30) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ r _
        (fun i => q8 (q25.run (q30.run i))) q59 (Rep.reidx (Rep.reidx q9 q25) q30) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q4 _ q32 _
        (fun (i : ShelfModel.Sample) => if h : (q2 (q25.run (q30.run i))).a ≤ q5 (q25.run (q30.run i)) ∧ q5 (q25.run (q30.run i)) < q8 (q25.run (q30.run i)) ∧ q8 (q25.run (q30.run i)) ≤ (q2 (q25.run
        (q30.run i))).b then { a := q5 (q25.run (q30.run i)), b := q8 (q25.run (q30.run i)), pos := q43 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ)
                                 (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5 (q25.run (q30.run i)))) (q8 (q25.run (q30.run i)))).1.1.2).pos h.left, lt := h.right.left, t := (q2 (q25.run
                                 (q30.run i))).t, t_pos := Stamp.t_pos (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                 Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5 (q25.run (q30.run i)))) (q8 (q25.run (q30.run i)))).1.1.2, b_le := q44 h.right.right (q46 (Stamp.b_le (Sigma.mk (β := fun
        (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5 (q25.run (q30.run i)))) (q8 (q25.run
        (q30.run i)))).1.1.2) (q47 h.left q49)) } else q2 (q25.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (I._proof_1 q32) _ q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I q32) _ (fun (i : ShelfModel.Sample) => Stamp.toBand (if h : (q2 (q25.run (q30.run i))).a ≤ q5 (q25.run (q30.run i)) ∧ q5 (q25.run (q30.run i)) < q8 (q25.run
        (q30.run i)) ∧ q8 (q25.run (q30.run i)) ≤ (q2 (q25.run (q30.run i))).b then { a := q5 (q25.run (q30.run i)), b := q8 (q25.run (q30.run i)), pos := q43 (Stamp.toBand (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ)
                                                                                        (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5
                                                                                        (q25.run (q30.run i)))) (q8 (q25.run (q30.run i)))).1.1.2).pos h.left, lt := h.right.left, t := (q2 (q25.run (q30.run i))).t, t_pos := Stamp.t_pos
                                                                                        (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun
                                                                                        (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5 (q25.run (q30.run i)))) (q8 (q25.run
                                                                                        (q30.run i)))).1.1.2, b_le := q44 h.right.right (q46 (Stamp.b_le (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Stamp) × ℝ) => ℝ) (Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Stamp) PUnit.unit (q2 (q25.run (q30.run i)))) (q5 (q25.run (q30.run i)))) (q8 (q25.run (q30.run i)))).1.1.2) (q47 h.left q49)) } else q2 (q25.run
        (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (I q32)) _ q64 :); have q66 := (Transfer.tr_eq _ _ (a q32) _ _ _ q65 (Rep.reidx (Rep.reidx q6 q25) q30) :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (I q32)) _ q64 :); have q68 := (Transfer.tr_eq _ _ (b q32) _ _ _ q67 (Rep.reidx (Rep.reidx q9 q25) q30) :); have q70 := (fun (q69 : ShelfModel.Sample) => q0 (q26
        (q30.run q69)) (q31 q69) :); have q71 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q66 q68) q70 :); (Transfer.doneBase q30.stage _ q71 :) :); (Transfer.dischargeProof _ _ _ h _ q29 q72 :) :);
        (Transfer.dischargeProof _ _ _ c _ q24 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q78 :)
      exact Transfer.doneClose _ _ q80); clear s l r trim c h; intro s l r c h)
  rw [dif_pos (And.intro c.1 ⟨h,c.2.2⟩)]
  exact ⟨rfl,rfl⟩

theorem Cell.trim_mu (c : s.Cell l r) (h : l < r) :
    (s.trim l r).mu = s.muOn l r := by
  rw [← muOn_full,(full _).muOn,c.muOn,(c.trim h).1,(c.trim h).2,trim_t]

theorem Cell.trim_nu (c : s.Cell l r) (h : l < r) :
    (s.trim l r).nu = s.nuOn l r := by
  rw [nu,c.nuOn,(c.trim h).1,(c.trim h).2,trim_t]

set_option maxHeartbeats 4000000 in
theorem Mod.trim {g : Scale} (hs : s.Mod g) (l r : ℝˢ) :
    (s.trim l r).Mod g := by
  have h := HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Slot.trim s l r
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := t q2
   let q7 := Tropic.Step.one q5
   let q9 := I q2
   let q10 := HB.a q9
   let q12 := HB.a (I s)
   let q13 := Tropic.Step.zero q5
   have q14 := Tropic.Step.inv_good q5 q12 ((a s)⁻¹) rfl true true
   have q15 := Tropic.Step.inv_good q5 q12 ((a s)⁻¹) rfl false false
   have q18 := fun (q11 : Tropic.Good q5 false false q12) => have q16 := (Tropic.Step.of_zero q5 ((a s)⁻¹) true (Iff.mpr q15 q11) :);
     (@Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q13 q12) (HB.a_pos (I s)) (Iff.mp q14 q16) :)
   have q19 := Tropic.Step.cmp_link q5 (Scale.v g) q12 q7 (@And.left _ _ hs) q18
   let q21 := Tropic.Step.two q5
   have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q23 := Tropic.Op.scaleMul q5 2 q12 (2 * a s) 1 2 rfl (Tropic.Op.castRow q5 2)
   let q24 := (a q2)⁻¹
   let q25 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => t s)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q12 q10)
                                      fun h => q10) (Tropic.fork q5 5 (fun h => q12) fun h => q24))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => (a s)⁻¹) fun h => 2 * a s) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5
     (HB.b (I s)) (2 * a s)) fun h => HB.b (I s))) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (HB.b q9) (HB.b (I s))) fun h => HB.b q9) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 (HB.b q9) q10) fun h =>
     Tropic.Op.sub q5 q6 (t s)))) }
   have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q25 8 (2 * a s) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) _ _ q23
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 9 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 8 (2 * a s) 19 rfl rfl) _ _
     (@Tropic.spot_intro q5 q25 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q25 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q25 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q25 _ (@Tropic.Lin.radd q5 q25 _ _ (@Tropic.spot_intro q5 q25 13 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q25 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
   have q29 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   have q34 := fun (q32 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b q9) q10)) => Iff.mp (Tropic.Op.ltNot q5 q10 (HB.b q9)) (HB.lt q9) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q10) (@Tropic.Step.sign_cover q5 _ q32))
   have q35 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q25 13 _ 19 rfl rfl) (Classical.byContradiction q34)
   have q36 := Tropic.spot_intro q5 q25 11 (Tropic.Op.sub q5 (HB.b q9) (HB.b (I s))) 19 rfl rfl
   have q37 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b q9) (HB.b (I s)))) (Tropic.Op.leSub q5 (HB.b q9) (HB.b (I s))) (And.right h)
   have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q36 q37) (Tropic.Pack.spot (Nat.pow 19 13)) q35
   have q39 := Tropic.spot_intro q5 q25 9 (Tropic.Op.sub q5 (HB.b (I s)) (2 * a s)) 19 rfl rfl
   have q40 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b (I s)) (2 * a s))) (Tropic.Op.leSub q5 (HB.b (I s)) (2 * a s)) (b_le s)
   have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q39 q40) _ q38
   have q44 := fun (q20 : ¬Tropic.Cmp q5 q21 q10 q12) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) q20 :); have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q30 2 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q31) _ q41 :);
     (Tropic.Lin.finish q5 q25 true q10 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro q5 _ 4 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
        (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
        (Tropic.Pack.spot (Nat.pow 19 13))))) q42 0 (@Tropic.checked q5 q25 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q13 q10) (@HB.a_pos q9)) :)
   have q49 := fun (q45 : Tropic.Good q5 false false q10) => have q46 := (Iff.mpr (Tropic.Step.inv_good q5 q10 q24 rfl false false) q45 :); have q47 := (Iff.mp (Tropic.Step.inv_good q5 q10 q24 rfl true true)
     (Tropic.Step.of_zero q5 q24 true q46) :); (@Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q13 q10) (HB.a_pos q9) q47 :)
   have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) (Classical.byContradiction q44) q49 (Tropic.Mag.twoMark q5 (Scale.v g))
   have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q12 _ (@Tropic.spot_intro q5 _ 5 q12 19 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 0 q7 19 rfl rfl) (@And.left _ _ hs) q18 (@Tropic.Mag.rootMark q5 _)) _ q50
   have q53 := fun (q8 : ¬Tropic.Cmp q5 (Scale.v g) q10 q7) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q10 19 rfl rfl) q8 q19 _ q51
     (@Tropic.checked q5 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
   have q55 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 7 ((a s)⁻¹) 19 rfl rfl) rfl q18
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q25 _ _ (@Tropic.Mag.negUnit q5 q25 _ (@Tropic.Mag.ofInv q5 q25 q10 _ (Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) q24 _ (Tropic.spot_intro q5 q25 6 q24 19 rfl rfl) rfl q49))) _
     (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q55)
   have q59 := fun (q57 : Tropic.Good q5 false false (a s)⁻¹) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q13 q12) (HB.a_pos (I s)) (@Iff.mp _ _ q14 (@Tropic.Step.of_zero q5 _ _ q57))
   have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 7 ((a s)⁻¹) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q7 19 rfl rfl) (And.left (@And.right _ _ hs)) q59 (Tropic.Mag.rootMark q5 (Scale.v g))
   have q63 := Tropic.spot_intro q5 q25 3 (Tropic.Op.sub q5 q12 q10) 19 rfl rfl
   have q64 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q12 q10)) (Tropic.Op.leSub q5 q12 q10) (And.left h)
   have q68 := fun (q61 : ¬Tropic.Cmp q5 q21 q12 q10) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) q61 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 4))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q63 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q25 _ q12 _ (@Tropic.Lin.radd q5 q25 _ _
     (@Tropic.spot_intro q5 q25 3 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) q12 _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) (@Tropic.Op.subRow q5 q12 q10))) _ q65 :);
     (Tropic.Lin.finish q5 q25 true q12 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
        (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q66 0
        (@Tropic.checked q5 q25 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q13 q12) (HB.a_pos (I s))) :)
   have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 5 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 4 q10 19 rfl rfl) (Classical.byContradiction q68) q18 (Tropic.Mag.twoMark q5 (Scale.v g))
   have q70 := Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q60 _ q69)
   have q72 := fun (q54 : ¬Tropic.Cmp q5 (Scale.v g) q24 q7) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 6 q24 19 rfl rfl) q54 q19 _ q70
     (@Tropic.checked q5 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
   have q78 := fun (q76 : Tropic.Good q5 false false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q5 true true (t s)) (Tropic.Op.ltNot q5 q13 (t s)) (t_pos s) (Tropic.Step.of_zero q5 (t s) true q76)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 2 (t s) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 0 q7 19 rfl rfl) (And.right (@And.right _ _ hs)) q78 (Tropic.Mag.rootMark q5 (Scale.v g))
   have q82 := Tropic.spot_intro q5 q25 14 (Tropic.Op.sub q5 q6 (t s)) 19 rfl rfl
   have q83 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 _) (@trim_t s l r))
   have q87 := fun (q80 : ¬Tropic.Cmp q5 q21 q6 (t s)) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q25 2 (t s) 19 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 2))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q82 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q25 _ q6 _ (@Tropic.Lin.radd q5 q25 _ _
     (@Tropic.spot_intro q5 q25 14 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 2 (t s) 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q84 :);
     (Tropic.Lin.finish q5 q25 true q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot
        (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) q85 0
        (@Tropic.checked q5 q25 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q13 q6) (@t_pos q2)) :)
   have q90 := fun (q88 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q13 q6) (t_pos q2) (Tropic.Step.of_zero q5 q6 true q88)
   have q91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q25 2 (t s) 19 rfl rfl) (Classical.byContradiction q87) q90 (Tropic.Mag.twoMark q5 (Scale.v g))
   have q93 := fun (q1 : ¬Mod g q2) => have q75 := (fun (q3 : Tropic.Cmp q5 (Scale.v g) q6 q7) => have q73 := (@And.intro (Scale.Mod g q24) (Scale.Mod g q6) (Classical.byContradiction q72) q3 :); have q74 := (@And.intro (Scale.Mod g
     (a q2)) _ (Classical.byContradiction q53) q73 :); (q1 q74 :) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q75 q19 _
     (Tropic.Mag.plus _ _ _ _ q79 _ q91) (@Tropic.checked q5 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
   exact Classical.byContradiction q93)

end Slot
end OAI.NumberTheory.RankCircuits.Square
