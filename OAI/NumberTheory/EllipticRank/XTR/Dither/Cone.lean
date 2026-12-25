-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Step width. -/
structure Tilt (G : Scale) where
  b : ℕˢ
  mod : G.Mod b
  one : 1 ≤ b

namespace Tilt
variable (t : Tilt G)

def m := t.b + t.b*t.b
abbrev Row := HFin t.m
abbrev Col := HFin (2*t.m)

def B : G.R := G.res t.b
def M : G.R := G.res t.m

theorem mod_m : G.Mod t.m := by unfold m; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast (t.b + t.b * t.b)
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.two q5
                                           let q7 : (Hy ℝ) := hnatCast t.b
                                           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q10 := Tropic.Step.one q5
                                           have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                           have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                           have q14 := Tropic.X.NF.scale q5 q10 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                             (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q13
                                           have q17 := fun (q8 : ¬Tropic.Cmp q5 q6 2 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q5) q8 :); have q15 := (Tropic.X.D.donePos _ _ _ _
                                             (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q14 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q15) :)
                                           have q20 := fun (q18 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q18)
                                           have q21 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q17) q20
                                           let q23 := q7 * q7
                                           have q24 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q23) }) 0 q7 13 rfl rfl
                                           have q25 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q23) }) 2 q10 13 rfl rfl
                                           have q28 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q23) }) 1 q2 13 rfl rfl
                                           have q29 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q23) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
                                           let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                           let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q34
                                           have q36 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q7 _ _ _ 1 1 q12
                                           have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                           have q38 := Tropic.X.NF.mul q5 q7 q7 q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                             (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                             (Tropic.X.NF.setup q5)))) q35 rfl (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 q7) q37
                                           have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have q43 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q34)
                                           let q45 : (Hy ℝ) := hnatCast (t.b * t.b)
                                           have q46 := Tropic.Op.aliasEq q5 q45 q23 (Cash.NSARules.nat_mul t.b t.b)
                                           have q47 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q34
                                           have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                           have q49 := Tropic.X.NF.scale q5 q23 q45 q35 q35 0 1 0 0 rfl q46 q38 q48
                                           let q50 := q7 + q45
                                           let q51 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                           have q52 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup q5)))) q35
                                           have q53 := Tropic.X.NF.add q5 q7 q45 q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                             (Tropic.X.NF.setup q5)))) q35 q51 (@Eq.refl (Hy ℝ) q50) (Tropic.X.NF.atom q5 q7) q49 q52
                                           have q54 := Tropic.Op.aliasEq q5 q2 q50 (Cash.NSARules.nat_add t.b (t.b * t.b))
                                           have q55 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                           have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                           have q57 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                           have q58 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q48 q56 q57
                                           have q59 := Tropic.X.NF.scale q5 q50 q2 q51 q51 0 1 0 0 (@Eq.refl Bool true) q54 q53 q58
                                           have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                             (⟨1, 0, 0⟩) rfl
                                           have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                           have q63 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q60 q61 q62
                                           let q68 := Tropic.Mag.join q5 q6 (Scale.v G)
                                           have q69 := Tropic.Mag.ofUnit _ _ q68 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q25))
                                           have q73 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q23) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 13 1))))))) 13 rfl rfl
                                           have q80 := fun (q1 : ¬Scale.Mod G q2) => have q31 := (fun (q3 : Tropic.Cmp q5 q6 q2 q7) => have q22 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) :);
                                             have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (@mod G t) q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) _ _ q24 q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                             have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q28 q1 q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q29 :); (Tropic.Mag.finish _ _ q30 :) :); have q42 := (Tropic.X.D.small q5 true q2 true q7
                                             (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                             (Tropic.X.NF.atom q5 q7) q31 :); have q65 := (fun (q33 : ¬Tropic.Cmp q5 q6 q2 q23) => have q40 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q5 true q2 true q23 q35 q38 q33) q39 :);
                                             have q44 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q42 q41) q40 q43 :); have q64 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (t.b + t.b * t.b))
                                             (Tropic.X.D.doneNeg _ _ _ _ _ q44 q59 q63) :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1 q64 :) :); have q67 := (fun (q32 : Tropic.Good q5 false false q7) => Tropic.Step.cmp_link _ _ _ _
                                             (byContradiction q65) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (Tropic.Step.prod_left q5 q7 q7 q23 rfl q32) :); have q70 := (Tropic.Mag.ofUnit _ _ q68 _
                                             (@Tropic.Mag.ofMul q5 _ q7 _ q24 q7 _ q24 q23 _ (@Tropic.spot_intro q5 _ 3 q23 13 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q2 q23 (byContradiction q65) (Tropic.Step.cmp_z q5
                                             (Scale.v G) q2 q10 q1))) :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q68 _ q7 _ q24 q10 _ q25 (@mod G t) q67 (@Tropic.Mag.rightMark q5 q68 q6 _
                                             (@Tropic.Mag.rootMark q5 q68))) _ (@Tropic.Mag.weak q5 _ q68 q6 q2 _ q28 q23 _ (@Tropic.spot_intro q5 _ 3 q23 13 rfl rfl) (byContradiction q65) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1)
                                             (@Tropic.Mag.leftMark q5 q68 q6 _ (@Tropic.Mag.rootMark q5 q68))) :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) _ q71 :);
                                             have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q28 q31 q67 _ q72 q73 :); have q75 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q5 _ q68 _ q7 _ q24 q10 _ q25 (@mod G t) q67
                                             (@Tropic.Mag.rightMark q5 q68 q6 _ (@Tropic.Mag.rootMark q5 q68))) 2 :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.weak q5 _ q68 q6 q2 _ q28 q23 _
                                             (@Tropic.spot_intro q5 _ 3 q23 13 rfl rfl) (byContradiction q65) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q10 q1) (@Tropic.Mag.leftMark q5 q68 q6 _ (@Tropic.Mag.rootMark q5 q68))) :);
                                             have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) _ q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q28 q1 q21 _ q77 (@Tropic.checked q5 _ _ 13 rfl
                                             (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q78) :)
                                           exact byContradiction q80)

instance : G.Small (HFin t.b) := Scale.small_hFin t.mod
instance : G.Small t.Row := Scale.small_hFin t.mod_m
instance : G.Small t.Col := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 : (Hy ℝ) := hnatCast (2 * m t)
                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                  let q7 : (Hy ℝ) := hnatCast (m t)
                                                  let q8 := hnatCast 2 * q7
                                                  have q9 := Tropic.Op.aliasEq q6 q3 q8 (Cash.NSARules.nat_mul 2 (m t))
                                                  have q10 := Tropic.Op.aliasEq q6 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ q2)
                                                  have q11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                  have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q11 rfl
                                                  let q13 := Tropic.Step.one q6
                                                  let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                  have q15 := Tropic.X.NF.scale q6 q13 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q14 0 2 1 0 rfl (Tropic.Op.castRow q6 2)
                                                    (Tropic.X.NF.one q6) q12
                                                  have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q11 rfl
                                                  have q17 := Tropic.X.NF.scale q6 2 (hnatCast 2) q14 q14 0 1 0 0 rfl q10 q15 q16
                                                  let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                  have q19 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q18
                                                  have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
                                                  let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q18
                                                  have q22 := Tropic.X.NF.mul q6 (hnatCast 2) q7 q8 q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18) q21 rfl q17 (Tropic.X.NF.atom q6 q7) q20
                                                  have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
                                                  have q24 := Tropic.X.NF.scale q6 q8 q3 q21 q21 0 1 0 0 rfl q9 q22 q23
                                                  have q25 := Tropic.X.D.good q6 true q3 false q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18) (Tropic.X.NF.atom q6 q7) (Cash.NSARules.nat_nonneg (m t))
                                                  have q26 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q25 q20) q24
                                                  have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q19 rfl
                                                  have q38 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 1 q3 7 rfl rfl
                                                  have q39 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 2 q7 7 rfl rfl
                                                  have q42 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 0 q13 7 rfl rfl
                                                  have q43 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                  have q45 := fun (q1 : ¬Scale.Mod G q3) => have q32 := (fun (q4 : Tropic.Good q6 false false q7) => have q29 := (Tropic.X.D.good q6 true q3 true q7 (@Cash.Proof.leaf (Hy ℝ)
                                                    (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18) (Tropic.X.NF.atom q6 q7) (Tropic.Step.of_zero q6 q7 true q4) :); have q30 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                    (Tropic.X.D.scale _ _ _ _ _ _ _ _ q29 q28) q24 q27 :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q13 q1 (Tropic.Step.sign_zero _ _ q26 q30) :) :); have q33 := (Tropic.Step.cmp_link q6
                                                    (Scale.v G) q7 q13 (@mod_m G t) q32 :); have q37 := (fun (q34 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q35 := (Tropic.X.D.small q6 false q3 false q7 (@Cash.Proof.leaf (Hy ℝ)
                                                    (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q18) (Tropic.X.NF.atom q6 q7) q34 :); have q36 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q20) q24 :); (Tropic.Step.cmp_z q6
                                                    (Scale.v G) q3 q13 q1 q36 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q39 (byContradiction q37) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q13 q1) (Tropic.Mag.twoMark q6
                                                    (Scale.v G)) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ (@Tropic.spot_intro q6 _ 2 q7 7 rfl rfl) q13 _ (@Tropic.spot_intro q6 _ 0 q13 7 rfl rfl)
                                                    (@mod_m G t) q32 (@Tropic.Mag.rootMark q6 _)) _ q40 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ q38 q1 q33 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :)
                                                  exact byContradiction q45))

theorem B_pos : 0 < t.B := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         let q6 := Scale.R.val (Scale.res G (hnatCast t.b))
                                         let q7 := hnatCast t.b - q6
                                         let q9 := Tropic.Step.two q4
                                         have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                         have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                         let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                         have q15 := Tropic.X.NF.scale q4 q5 2 q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2)
                                           (Tropic.X.NF.one q4) q13
                                         have q18 := fun (q8 : ¬Tropic.Cmp q4 q9 2 q5) => have q11 := (Tropic.X.D.small _ false _ false q5 _ (Tropic.X.NF.one q4) q8 :); have q16 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q15 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q16) :)
                                         have q21 := fun (q19 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q19)
                                         have q22 := Tropic.Op.aliasEq q4 (hnatCast 1) q5 Cash.NSARules.nat_one
                                         have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                         have q24 := Tropic.X.NF.scale q4 q5 (hnatCast 1) q14 q14 0 1 0 0 rfl q22 (Tropic.X.NF.one q4) q23
                                         have q25 := Tropic.X.D.good q4 true q5 false (hnatCast 1) q14 q24 (trop_hnatCast 1)
                                         have q26 := Tropic.X.D.donePos _ _ _ _ q25 (Tropic.X.NF.one q4)
                                         have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast t.b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                           (⟨1, 0, 0⟩) rfl
                                         have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q14
                                         have q34 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q32 q33
                                         have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast 1) (hnatCast t.b)) q24 (Tropic.X.NF.atom q4 (hnatCast t.b)) q34
                                         have q36 := Tropic.X.Map.weak q4 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal 1 t.b
                                         have q37 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast 1) (hnatCast t.b))) q36 (@one G t)
                                         have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                         have q40 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q38 q32 q39
                                         have q41 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q35 q37) q40
                                         have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q43 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast t.b) (nat_lit 1)
                                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                         have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q42 q43
                                         have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast t.b) q6) (Tropic.X.NF.atom q4 (hnatCast t.b)) (Tropic.X.NF.atom q4 q6) q44
                                         have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast t.b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                           (⟨0, 1, 0⟩) rfl
                                         have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q42 q47 q39
                                         have q49 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                         have q50 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                           (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                                         have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q49 q47 q50
                                         have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                         have q54 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q42 q53
                                         have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q61 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q18) q21
                                         have q62 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q7) fun h => q5 }) 0 q7 5 rfl rfl
                                         have q63 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q7) fun h => q5 }) 1 q5 5 rfl rfl
                                         have q64 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G t))
                                         have q66 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q7) fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                         have q68 := fun (q1 : ¬0 < Scale.res G (hnatCast t.b)) => have q29 := (fun (q27 : ¬Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                                           (@Tropic.Op.ltNot q4 _ q6) q27)) :); have q30 := (Tropic.X.D.good _ _ q5 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6
                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q6) (byContradiction q29) :); have q59 := (fun (q2 : ¬Tropic.Promo q4 true q5 q7) =>
                                           have q46 := (Tropic.X.D.lack q4 q5 true q7 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                           (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                           (hnatCast t.b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q45 q2 :); have q52 := (Tropic.X.D.plus _ _ _ _ _ _ q41 (Tropic.X.D.negate _ _ _ _ _ q46 q48) q51 :);
                                           have q55 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q30 q31) q52 q54 :); have q57 := (Tropic.X.D.doneNeg _ _ _ _ _ q55 (Tropic.X.NF.one q4) q56 :); (Tropic.Step.cmp_link _ _ _ _
                                           (byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q26 q57) :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q59) :);
                                           have q65 := (Tropic.Mag.weak _ _ _ q9 _ _ q63 _ _ q62 q60 q61 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q63 q64
                                           (Tropic.Step.cmp_link _ q9 _ _ q60 q61) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
                                         exact byContradiction q68)
theorem M_pos : 0 < t.M := by unfold M m; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast (t.b + t.b * t.b)
                                           let q3 := Scale.res G q2
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.one q6
                                           let q9 := Tropic.Step.two q6
                                           let q10 : (Hy ℝ) := hnatCast t.b
                                           have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q14 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                           let q16 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q17 := Tropic.X.NF.scale q6 q7 2 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) 0 2 1 0 rfl (Tropic.Op.castRow q6 2)
                                             (Tropic.X.NF.one q6) q15
                                           have q20 := fun (q11 : ¬Tropic.Cmp q6 q9 2 q7) => have q13 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q6) q11 :); have q18 := (Tropic.X.D.donePos _ _ _ _
                                             (Tropic.X.D.scale _ _ _ _ _ _ _ _ q13 q15) q17 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q18) :)
                                           have q23 := fun (q21 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q21)
                                           have q24 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q20) q23
                                           have q26 := Tropic.Op.aliasEq q6 (hnatCast 1) q7 Cash.NSARules.nat_one
                                           have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                           have q28 := Tropic.X.NF.scale q6 q7 (hnatCast 1) q16 q16 0 1 0 0 rfl q26 (Tropic.X.NF.one q6) q27
                                           have q29 := Tropic.X.D.good q6 true q7 false (hnatCast 1) q16 q28 (trop_hnatCast 1)
                                           have q30 := Tropic.X.D.donePos _ _ _ _ q29 (Tropic.X.NF.one q6)
                                           have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                             (⟨1, 0, 0⟩) rfl
                                           have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q16
                                           have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q31 q32
                                           have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (hnatCast 1) q10) q28 (Tropic.X.NF.atom q6 q10) q33
                                           have q35 := Tropic.X.Map.weak q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal 1 t.b
                                           have q36 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hnatCast 1) q10)) q35 (@one G t)
                                           have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q39 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q31 q38
                                           have q40 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q34 q36) q39
                                           have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                           have q44 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                           have q45 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q31 q44
                                           have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q50 := fun (q25 : ¬Tropic.Cmp q6 q9 q7 q10) => have q43 := (Tropic.X.D.small q6 true q7 true q10 q42 (Tropic.X.NF.atom q6 q10) q25 :); have q46 := (Tropic.X.D.plus _ _ _ _ _ _
                                             (Tropic.X.D.negate _ _ _ _ _ q43 q41) q40 q45 :); have q48 := (Tropic.X.D.doneNeg _ _ _ _ _ q46 (Tropic.X.NF.one q6) q47 :);
                                             (Tropic.Step.cmp_link _ _ _ _ (byContradiction q20) q23 (Tropic.Step.sign_zero _ _ q30 q48) :)
                                           have q51 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q24
                                           let q52 := Scale.R.val q3
                                           let q53 := q2 - q52
                                           let q54 := q10 * q10
                                           have q55 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) 2 q10 13 rfl rfl
                                           have q56 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) 1 q7 13 rfl rfl
                                           have q57 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q56 (@mod G t) q51 (Tropic.Mag.rootMark q6 (Scale.v G))
                                           have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q56))) _ (@Tropic.Mag.weak q6 _ _ _ q10 _ q55 q7 _ q56 (@mod G t) q51
                                             (@Tropic.Mag.rightMark q6 _ q9 _ (@Tropic.Mag.rootMark q6 _)))
                                           let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                           let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q63
                                           have q65 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q10 _ _ _ 1 1 q14
                                           have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                           have q67 := Tropic.X.NF.mul q6 q10 q10 q54 q42 q42 q64 rfl (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q10) q66
                                           have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q71 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps
                                             (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q63)
                                           let q73 : (Hy ℝ) := hnatCast (t.b * t.b)
                                           have q74 := Tropic.Op.aliasEq q6 q73 q54 (Cash.NSARules.nat_mul t.b t.b)
                                           have q75 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q63
                                           have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
                                           have q77 := Tropic.X.NF.scale q6 q54 q73 q64 q64 0 1 0 0 rfl q74 q67 q76
                                           have q78 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q42 q64
                                           let q79 := q10 + q73
                                           let q80 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q64 q42
                                           have q81 := Tropic.X.NF.add q6 q10 q73 q79 q42 q64 q80 rfl (Tropic.X.NF.atom q6 q10) q77 q78
                                           have q82 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                           have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                           have q84 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q64 q42
                                           have q85 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q76 q83 q84
                                           have q86 := Tropic.X.NF.scale q6 q79 q2 q80 q80 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 q2 _ (@Cash.NSARules.nat_add _ _)) q81 q85
                                           have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q87 q31 q38
                                           have q91 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) 3 q2 13 rfl rfl
                                           have q92 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) 4 q54 13 rfl rfl
                                           have q93 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
                                           have q96 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h => q54)) })
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 13 3))))))) 13 rfl rfl
                                           have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q56))) _ (@Tropic.Mag.times q6 _ _ _
                                             (@Tropic.Mag.weak q6 _ _ _ q10 _ q55 q7 _ q56 (@mod G t) q51 (@Tropic.Mag.rightMark q6 _ q9 _ q93)) 2)
                                           have q101 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q60 := (fun (q8 : Tropic.Cmp q6 q9 q2 q10) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q6 _ _ q9 q2 _
                                             (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) q10 _ q55 q8 (@Tropic.Step.cmp_z q6 _ q2 q7 q4) (@Tropic.Mag.twoMark q6 _)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) q4 q24 _ q58 (@Tropic.checked q6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                                             have q70 := (Tropic.X.D.small q6 true q2 true q10 q42 (Tropic.X.NF.atom q6 q10) q60 :); have q90 := (fun (q62 : ¬Tropic.Cmp q6 q9 q2 q54) => have q69 := (Tropic.X.D.negate _ _ _ _ _
                                             (Tropic.X.D.small q6 true q2 true q54 q64 q67 q62) q68 :); have q72 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q70 q41) q69 q71 :); have q89 := (Tropic.Step.sign_zero q6 q2
                                             (trop_hnatCast (t.b + t.b * t.b)) (Tropic.X.D.doneNeg _ _ _ _ _ q72 q86 q88) :); (Tropic.Step.cmp_z _ _ _ _ q4 q89 :) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ q92
                                             (byContradiction q90) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.leftMark _ _ _ _ q93) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
                                             (@Tropic.Mag.ofMul q6 _ q10 _ q55 q10 _ q55 q54 _ (@Tropic.spot_intro q6 _ 4 q54 13 rfl rfl) rfl (@Tropic.Step.prod_nz q6 q10 q10 q54 rfl q51 q51))) _ q94 :);
                                             have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ q91 q60 q51 _ (Tropic.Mag.plus _ _ _ _ q61 _ q95) q96 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q91 q4 q24 _
                                             (Tropic.Mag.plus _ _ _ _ q98 _ q95) (@Tropic.checked q6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q99) :)
                                           have q102 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (byContradiction q101)
                                           have q103 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q53) (@Iff.refl _) q102
                                           let q108 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q111 := Tropic.X.D.good q6 true q54 false q73 q64 q77 (trop_hnatCast (t.b * t.b))
                                           have q112 := Tropic.X.D.good q6 true q10 false q54 q64 q67 (Tropic.X.D.donePos _ _ _ _ q111 q67)
                                           have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q64
                                           have q115 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q113 q114
                                           have q116 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q115 q84
                                           have q117 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q52) q86 (Tropic.X.NF.atom q6 q52) q116
                                           have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q113 q68 q38
                                           have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q118 q41 q38
                                           have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q108)
                                           have q122 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q68 q121
                                           have q123 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q108) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
                                             (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                           have q124 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q122 q123
                                           have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1)
                                             (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                           have q126 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q113 q125
                                           have q133 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) 0 q53 13 rfl rfl
                                           have q134 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q55 (byContradiction q50) q24 (Tropic.Mag.twoMark q6 (Scale.v G))
                                           have q136 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q53) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                             q54)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                           have q138 := fun (q1 : ¬0 < q3) => have q107 := (fun (q105 : ¬Tropic.Good q6 true true q52) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q52) q105)) :);
                                             have q109 := (Tropic.X.D.good q6 true q10 true q52 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q108) (Tropic.X.NF.atom q6 q52) (byContradiction q107) :); have q131 := (fun
                                             (q104 : ¬Tropic.Promo q6 true q10 q53) => have q120 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q117 q104) q119 :); have q127 := (Tropic.X.D.plus _ _ _ _ _ _
                                             (Tropic.X.D.negate _ _ _ _ _ q109 q110) (Tropic.X.D.plus _ _ _ _ _ _ q112 q120 q124) q126 :); have q128 := (Tropic.X.D.doneNeg _ _ _ _ _ q127 (Tropic.X.NF.atom q6 q10) q31 :);
                                             have q129 := (Tropic.Step.sign_zero q6 q10 (Cash.NSARules.nat_nonneg t.b) q128 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q50) q24 q129 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _
                                             (byContradiction q131) :); have q135 := (Tropic.Mag.weak _ _ _ q9 _ _ q55 _ _ q133 q132 q51 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ q133 _ _ q56 q103
                                             (Tropic.Step.cmp_link _ q9 _ _ q132 q51) _ (Tropic.Mag.plus _ _ _ _ q134 _ q135) q136 :); (Tropic.Mag.finish _ _ q137 :)
                                           exact byContradiction q138)
theorem MB : t.M = t.B + t.B*t.B := by unfold B M m; (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Hy ℝ) := hnatCast (t.b + t.b * t.b)
                                                      let q3 := Scale.res G q2
                                                      let q4 : (Hy ℝ) := hnatCast t.b
                                                      let q5 := Scale.res G q4
                                                      let q6 := q5 * q5
                                                      let q7 := q5 + q6
                                                      have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                      let q11 := Scale.R.val q5
                                                      let q12 := q4 - q11
                                                      let q14 := Tropic.Step.two q10
                                                      let q15 := Scale.R.val q3
                                                      let q16 := q11 + Scale.R.val q6
                                                      let q17 := Tropic.Op.sub q10 q15 q16
                                                      let q18 := Tropic.Op.mul q10 q12 q12
                                                      let q19 : (Hy ℝ) := hnatCast (t.b * t.b)
                                                      let q20 := q4 * q4
                                                      have q21 := Tropic.Op.aliasEq q10 q19 q20 (Cash.NSARules.nat_mul t.b t.b)
                                                      have q22 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                                                      have q23 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q4 _ _ _ 1 1 q22
                                                      have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                      let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q27 := Tropic.X.NF.mul q10 q4 q4 q20 q25 q25 q26 rfl (Tropic.X.NF.atom q10 q4) (Tropic.X.NF.atom q10 q4) q24
                                                      have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                      have q30 := Tropic.X.NF.scale q10 q20 q19 q26 q26 0 1 0 0 rfl q21 q27 q29
                                                      have q31 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q25 q26
                                                      let q32 := q4 + q19
                                                      let q33 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q26 q25
                                                      have q34 := Tropic.X.NF.add q10 q4 q19 q32 q25 q26 q33 rfl (Tropic.X.NF.atom q10 q4) q30 q31
                                                      have q35 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                                      have q37 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q26 q25
                                                      have q38 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q29 q36 q37
                                                      have q39 := Tropic.X.NF.scale q10 q32 q2 q33 q33 0 1 0 0 rfl (@Tropic.Op.aliasEq q10 q2 _ (@Cash.NSARules.nat_add _ _)) q34 q38
                                                      have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q25
                                                      have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩)
                                                        (⟨1, 0, 0⟩) rfl
                                                      have q42 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q41 q40
                                                      have q43 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q42 q37
                                                      have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q2 q15) q39 (Tropic.X.NF.atom q10 q15) q43
                                                      let q46 := q2 - q15
                                                      let q48 := Tropic.Step.one q10
                                                      have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q22 rfl
                                                      have q53 := Tropic.X.NF.scale q10 q48 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) 0 2 1 0 rfl (Tropic.Op.castRow q10 2) (Tropic.X.NF.one q10) q52
                                                      have q56 := fun (q49 : ¬Tropic.Cmp q10 q14 2 q48) => have q51 := (Tropic.X.D.small _ false _ false q48 _ (Tropic.X.NF.one q10) q49 :); have q54 := (Tropic.X.D.donePos _ _ _ _
                                                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q51 q52) q53 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q10 2) (Tropic.Step.of_zero _ _ true q54) :)
                                                      have q59 := fun (q57 : Tropic.Good q10 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q10 2) (Tropic.Step.of_zero _ _ true q57)
                                                      have q60 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q56) q59
                                                      let q61 := q11 * q11
                                                      let q62 := Tropic.Op.mul q10 q11 q12
                                                      have q63 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                             q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 1 q48 23 rfl rfl
                                                      have q64 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q63)
                                                      have q69 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                             q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 6 q11 23 rfl rfl
                                                      let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      let q84 := Tropic.Mag.join q10 q14 (Scale.v G)
                                                      let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q95 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 1 q22
                                                      have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                      have q97 := Tropic.X.NF.mul q10 q11 q11 q61 q74 q74 q94 (@Eq.refl (Hy ℝ) q61) (Tropic.X.NF.atom q10 q11) (Tropic.X.NF.atom q10 q11) q96
                                                      have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      have q100 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      let q108 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q25
                                                      have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q110 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q109 q40
                                                      have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q4 q11) (Tropic.X.NF.atom q10 q4) (Tropic.X.NF.atom q10 q11) q110
                                                      have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10))
                                                      have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q109 q112 q113
                                                      have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                                                      have q117 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 q35
                                                      have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                                      let q119 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                        (Tropic.X.NF.setup q10)))
                                                      have q120 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q119)
                                                      have q121 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q116 q118 q120
                                                      have q122 := Tropic.X.NF.mul _ q11 _ q62 _ _ _ (@Eq.refl (Hy ℝ) q62) (Tropic.X.NF.atom q10 q11) q111 q121
                                                      have q135 := Tropic.Mag.ofUnit q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                              q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q64
                                                      have q137 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                              q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 7 q61 23 rfl rfl
                                                      have q138 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                              q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 5 q2 23 rfl rfl
                                                      have q145 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q119
                                                      have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q145 rfl
                                                      have q147 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q148 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q147 (@Eq.refl Bool true)
                                                      have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q119)
                                                      have q150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q148 q146 q149
                                                      have q152 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                      have q153 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 q152
                                                      have q154 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q153 rfl
                                                      have q155 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q119) q26
                                                      have q156 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q154 q24 q155
                                                      have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                      have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q117 rfl
                                                      have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q119)
                                                      have q160 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q157 q158 q159
                                                      have q161 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q94 q26
                                                      have q162 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q119 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q94 q26) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q119)
                                                      have q164 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q161 q162 q163
                                                      have q165 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q160 q156 q164
                                                      have q166 := Tropic.X.NF.mul _ _ _ q18 _ _ _ rfl q111 q111 q165
                                                      have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q119 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                      have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩)
                                                        (⟨0, 1, 0⟩) rfl
                                                      have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q99 q168 q113
                                                      have q170 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q169 q167 q113
                                                      have q172 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                        (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q173 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q174 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q172 q173
                                                      have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩)
                                                        (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))))
                                                      have q176 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q174 q167 q175
                                                      have q177 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q74 q94
                                                      have q178 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q94 q74) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩)
                                                        (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q179 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q177 q178
                                                      have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q94 q74) (@Cash.Proof.leaf
                                                        (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))) (@Cash.Proof.leaf (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q181 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q179 q180
                                                      have q183 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q183 q109 q113
                                                      have q185 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q186 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q184 q185
                                                      have q187 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q188 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q186 q187
                                                      have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩)
                                                        (⟨1, 0, 0⟩) rfl
                                                      have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩)
                                                        (⟨1, 0, 0⟩) rfl
                                                      have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q189 q190 q113
                                                      have q202 := fun (q47 : ¬Tropic.Cmp q10 (Scale.v G) q2 q48) => have q73 := (fun (q67 : Tropic.Promo q10 true q2 q11) => have q68 := (Tropic.Step.cmp_link _ q14 _ _
                                                        (Tropic.Step.promo_cmp _ _ _ _ q67) (Tropic.Step.cmp_z _ _ _ _ q47) :); have q70 := (Tropic.Mag.weak q10
                                                        ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h => q18)) (Tropic.fork q10 5
                                                        (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61) fun h => q62))) }) (Scale.v G) (Scale.v G) q11 (Tropic.Pack.spot
                                                        (Nat.pow 23 6)) q69 q48 (Tropic.Pack.spot (Nat.pow 23 1)) q63 (Tropic.X.G.upper _ _ _ (XRTrop.val G q5) rfl) q68 (Tropic.Mag.rootMark q10 (Scale.v G)) :);
                                                        have q71 := (Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) _ _ q69 (Tropic.Step.promo_cmp _ _ _ _ q67) (Tropic.Step.cmp_z _ _ _ _ q47)
                                                        (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71)
                                                        (@Tropic.checked q10 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q75 := (Tropic.X.D.lack q10 q2 true q11 q74 (Tropic.X.NF.atom q10 q11) q73 :); have q80 := (fun
                                                        (q78 : Tropic.Cmp q10 q14 q2 q11) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _ (@Tropic.Mag.plus q10 _ _ _
                                                        (@Tropic.Mag.weak q10 _ _ _ q11 _ q69 q48 _ q63 (Tropic.X.G.upper _ _ _ (XRTrop.val G q5) rfl) (@Tropic.Step.cmp_link q10 q14 q2 q11 q78 (Tropic.Step.cmp_z _ _ _ _ q47))
                                                        (Tropic.Mag.rootMark q10 (Scale.v G))) _ (@Tropic.Mag.weak q10 _ _ q14 q2 _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q11 _ q69 q78 (Tropic.Step.cmp_z _ _ _ _ q47)
                                                        (Tropic.Mag.twoMark q10 (Scale.v G)))) (@Tropic.checked q10 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q93 := (fun (q77 : Tropic.Cmp q10 q14 q2 q61) => have q83 := (fun
                                                        (q81 : Tropic.Good q10 false false q11) => Tropic.Step.cmp_link _ _ _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Step.prod_left q10 q11 q11 q61 rfl q81) :);
                                                        have q85 := (Tropic.Mag.ofUnit _ _ q84 _ (@Tropic.Mag.ofMul q10 _ q11 _ q69 q11 _ q69 q61 _ (@Tropic.spot_intro q10 _ 7 q61 23 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q14 q2 q61 q77
                                                        (Tropic.Step.cmp_z _ _ _ _ q47))) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q64) _ q85 :); have q87 := (Tropic.Mag.plus _ _ _ _
                                                        (@Tropic.Mag.weak q10 _ q84 _ q11 _ q69 q48 _ q63 (Tropic.X.G.upper _ _ _ (XRTrop.val G q5) rfl) q83 (@Tropic.Mag.rightMark q10 q84 q14 _ (@Tropic.Mag.rootMark q10 q84))) _
                                                        (@Tropic.Mag.weak q10 _ q84 q14 q2 _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q61 _ (@Tropic.spot_intro q10 _ 7 q61 23 rfl rfl) q77 (Tropic.Step.cmp_z _ _ _ _ q47)
                                                        (@Tropic.Mag.leftMark q10 q84 q14 _ (@Tropic.Mag.rootMark q10 q84))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q80 q83 _
                                                        (Tropic.Mag.plus _ _ _ _ q86 _ q87) (@Tropic.checked q10 _ _ 23 rfl rfl) :); have q89 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q10 _ q84 _ q11 _ q69 q48 _ q63
                                                        (Tropic.X.G.upper _ _ _ (XRTrop.val G q5) rfl) q83 (@Tropic.Mag.rightMark q10 q84 q14 _ (@Tropic.Mag.rootMark q10 q84))) 2 :); have q90 := (Tropic.Mag.plus _ _ _ _ q89 _
                                                        (@Tropic.Mag.weak q10 _ q84 q14 q2 _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q61 _ (@Tropic.spot_intro q10 _ 7 q61 23 rfl rfl) q77 (Tropic.Step.cmp_z _ _ _ _ q47)
                                                        (@Tropic.Mag.leftMark q10 q84 q14 _ (@Tropic.Mag.rootMark q10 q84))) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _
                                                        (Tropic.Mag.plus _ _ _ _ q86 _ q90) (@Tropic.checked q10 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q91) :) :);
                                                        have q98 := (Tropic.X.D.small q10 true q2 true q61 q94 q97 q93 :); have q101 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q75 q76)
                                                        (Tropic.X.D.negate _ _ _ _ _ q98 q99) q100 :); have q107 := (fun (q102 : Tropic.Promo q10 true q2 q12) => have q103 := (Tropic.Step.cmp_link _ q14 _ _
                                                        (Tropic.Step.promo_cmp _ _ _ _ q102) (Tropic.Step.cmp_z _ _ _ _ q47) :); have q104 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63
                                                        (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod G t))) q103 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q10 _ _ q14 q2 _
                                                        (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q12 _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q102) (Tropic.Step.cmp_z _ _ _ _ q47)
                                                        (Tropic.Mag.twoMark q10 (Scale.v G))) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _ q105
                                                        (@Tropic.checked q10 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :); have q115 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q10 q2 true q12 q108 q111 q107) q114 :);
                                                        have q144 := (fun (q123 : Tropic.Promo q10 true q2 q62) => have q126 := (fun (q124 : Tropic.Good q10 false false q11) => Tropic.Step.cmp_link _ q14 _ _
                                                        (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Step.prod_left q10 q11 q12 q62 rfl q124) :);
                                                        have q127 := (Tropic.Step.prod_nz q10 q11 q11 q61 rfl q126 q126 :); have q128 := (Tropic.Mag.ofMul _ _ _ _ q69 _ _ q69 _ _ (@Tropic.spot_intro q10 _ 7 q61 23 (@Eq.refl
                                                        (Hy ℝ) q61) rfl) rfl q127 :); have q129 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q128) :); have q132 := (fun (q130 : Tropic.Good q10 false false q12) =>
                                                        Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Step.prod_right q10 q11 q12 q62 rfl q130) :);
                                                        have q133 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4)
                                                        (@mod G t))) q132 :); have q134 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.times _ _ _ _ q133 2) :); have q136 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                                                        (@Tropic.Mag.ofMul q10 _ q11 _ q69 q12 _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q62 _ (@Tropic.spot_intro q10 _ 8 q62 23 (@Eq.refl (Hy ℝ) q62) rfl) (@Eq.refl (Hy ℝ) q62)
                                                        (@Tropic.Step.cmp_link q10 q14 q2 q62 (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q47))) :); have q139 := (Tropic.Mag.strong _ _
                                                        (Scale.v G) _ _ _ q137 _ _ q138 q93 q127 :); have q140 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q10 _ _ q14 q2 _ q138 q62 _ (@Tropic.spot_intro q10 _ 8 q62 23 (@Eq.refl
                                                        (Hy ℝ) q62) rfl) (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q10 (Scale.v G))) 2 :); have q141 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.times _ _ _ _ q136 2) _ (Tropic.Mag.plus _ _ _ _ q139 _ q140) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q134) _ q141 :);
                                                        have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _ q142 (@Tropic.checked q10 _ _ 23 rfl rfl) :);
                                                        (Tropic.Mag.finish _ _ q143 :) :); have q151 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q122 q144) q150 :); have q194 := (fun (q66 : ¬Tropic.Cmp q10 q14 q2 q18) =>
                                                        have q171 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q166 q66) q170 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _ q115
                                                        (Tropic.X.D.plus _ _ _ _ _ _ q151 q171 q176) q181 :); have q192 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q101 q182 q188) q39 q191 :);
                                                        have q193 := (Tropic.Step.sign_zero q10 q2 (trop_hnatCast (t.b + t.b * t.b)) q192 :); (Tropic.Step.cmp_z _ _ _ _ q47 q193 :) :); have q196 := (fun
                                                        (q65 : Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Step.prod_left q10 q12 q12 q18 rfl q65) :);
                                                        have q197 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4)
                                                        (@mod G t))) q196 :); have q198 := (Tropic.Mag.times _ _ _ _ q197 2 :); have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q12 _
                                                        (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q12 _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 3 q18 23 rfl rfl) rfl
                                                        (@Tropic.Step.cmp_link q10 q14 q2 q18 (byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q47)))) _ (@Tropic.Mag.weak q10 _ _ q14 q2 _ q138 q18 _
                                                        (@Tropic.spot_intro q10 _ 3 q18 23 rfl rfl) (byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q10 (Scale.v G))) :); have q200 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.plus _ _ _ _ q135 _ q198) _ q199 :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q48 23 rfl rfl) _ _
                                                        (@Tropic.spot_intro q10 _ 5 q2 23 rfl rfl) q47 q60 _ q200 (@Tropic.checked q10 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q201 :)
                                                      have q203 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (byContradiction q202)
                                                      have q204 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q48 q46) (@Iff.refl _) q203
                                                      have q208 := Tropic.X.G.sub _ _ _ q16 _ (XRTrop.val G q3) (XRTrop.val G q7) (Tropic.Op.subRow q10 q15 q16)
                                                      have q209 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                              q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 2 q17 23 rfl rfl
                                                      have q211 := Tropic.Mag.rootMark q10 (Scale.v G)
                                                      have q216 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q41 q112 q113
                                                      have q217 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q168 q216 q113
                                                      have q222 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q4 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q223 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q15 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q224 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q190 q223
                                                      have q225 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                        (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q222 q224 q225
                                                      have q235 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q84)
                                                      have q243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q145 rfl
                                                      have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q147 rfl
                                                      have q245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q119)
                                                      have q246 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q244 q243 q245
                                                      have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q119 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                      have q249 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                                                        (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q250 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q26
                                                      have q251 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q249 q250
                                                      have q252 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                        (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) q26)
                                                      have q253 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q251 q248 q252
                                                      have q255 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                        (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))))
                                                      have q256 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q100 q189 q255
                                                      have q257 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                        (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                        (Tropic.X.NF.setup q10) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q258 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q256 q257
                                                      have q259 := Tropic.X.NF.add q10 q11 q61 q16 q74 q94 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q94 q74) rfl (Tropic.X.NF.atom q10 q11) q97 q177
                                                      have q260 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q15 (nat_lit 1)
                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
                                                      have q261 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q184 q260
                                                      have q262 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q15 q16) (Tropic.X.NF.atom q10 q15) q259 q261
                                                      have q271 := Tropic.spot_intro q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                              q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61)
                                                        fun h => q62))) }) 0 q12 23 rfl rfl
                                                      have q272 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q48 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod G t))
                                                      have q273 := Tropic.checked q10 ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h =>
                                                                                           q18)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61) fun h =>
                                                        q62))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 2)))))))) 23 rfl rfl
                                                      have q275 := fun (q1 : ¬q3 = q7) => have q207 := (fun (q205 : Tropic.Good q10 false false q17) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q7) (@Iff.mpr _ _
                                                        (Tropic.Op.eqSub q10 q15 q16) q205)) :); have q210 := (Tropic.X.G.lower _ _ _ q208 rfl q207 :); have q212 := (Tropic.Mag.weak q10
                                                        ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h => q18)) (Tropic.fork q10 5
                                                        (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61) fun h => q62))) }) (Scale.v G) (Scale.v G) q48 (Tropic.Pack.spot
                                                        (Nat.pow 23 1)) q63 q17 (Tropic.Pack.spot (Nat.pow 23 2)) q209 q210 q60 q211 :); have q215 := (fun (q45 : Tropic.Cmp q10 q14 q17 q46) => have q213 := (Tropic.Mag.plus _ _ _ _ q212 _
                                                        (@Tropic.Mag.weak q10 _ _ q14 q17 _ q209 q46 _ (@Tropic.spot_intro q10 _ 4 q46 23 rfl rfl) q45 q207 (Tropic.Mag.twoMark q10 (Scale.v G))) :);
                                                        have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 4 q46 23 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 1 _ 23 rfl rfl) q204
                                                        (Tropic.Step.cmp_link _ _ _ _ q45 q207) _ q213 (@Tropic.checked q10 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q214 :) :); have q218 := (Tropic.X.D.negate _ _ _ _ _
                                                        (Tropic.X.D.small _ false _ true _ _ q44 q215) q217 :); have q221 := (fun (q219 : Tropic.Cmp q10 q14 q17 q12) => have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod G t))) (Tropic.Step.cmp_link _ _ _ _ q219 q207) _
                                                        (@Tropic.Mag.plus q10 _ _ _ q212 _ (@Tropic.Mag.weak q10 _ _ q14 q17 _ q209 q12 _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q219 q207 (Tropic.Mag.twoMark q10 (Scale.v G))))
                                                        (@Tropic.checked q10 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q220 :) :); have q227 := (Tropic.X.D.plus _ _ _ _ _ _ q218
                                                        (Tropic.X.D.small _ false _ false _ _ q111 q221) q226 :); have q242 := (fun (q228 : Tropic.Cmp q10 q14 q17 q62) => have q231 := (fun (q229 : Tropic.Good q10 false false q12) =>
                                                        Tropic.Step.cmp_link _ _ _ _ q228 q207 (Tropic.Step.prod_right q10 q11 q12 q62 rfl q229) :); have q234 := (fun (q232 : Tropic.Good q10 false false q11) =>
                                                        Tropic.Step.cmp_link _ _ _ _ q228 q207 (Tropic.Step.prod_left q10 q11 q12 q62 rfl q232) :); have q236 := (Tropic.Mag.weak q10
                                                        ({ base := 23, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q48) (Tropic.fork q10 2 (fun h => q17) fun h => q18)) (Tropic.fork q10 5
                                                        (Tropic.fork q10 4 (fun h => q46) fun h => q2) (Tropic.fork q10 6 (fun h => q11) (Tropic.fork q10 7 (fun h => q61) fun h => q62))) }) q84 (Scale.v G) q11 (Tropic.Pack.spot
                                                        (Nat.pow 23 6)) q69 q48 (Tropic.Pack.spot (Nat.pow 23 1)) q63 (Tropic.X.G.upper _ _ _ (XRTrop.val G q5) rfl) q234 q235 :); have q237 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.ofUnit _ _ q84 _ q64) _ q236 :); have q238 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q84 _ (@Tropic.Mag.ofMul q10 _ q11 _ q69 q12 _
                                                        (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q62 _ (@Tropic.spot_intro q10 _ 8 q62 23 (@Eq.refl (Hy ℝ) q62) rfl) (@Eq.refl (Hy ℝ) q62)
                                                        (@Tropic.Step.cmp_link q10 q14 q17 q62 q228 q207))) _ (@Tropic.Mag.weak q10 _ q84 q14 q17 _ q209 q62 _ (@Tropic.spot_intro q10 _ 8 q62 23 (@Eq.refl (Hy ℝ) q62) rfl) q228 q207
                                                        (@Tropic.Mag.leftMark q10 q84 q14 _ (Tropic.Mag.rootMark q10 q84))) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q209 q221 q231 _
                                                        (Tropic.Mag.plus _ _ _ _ q237 _ q238) (@Tropic.checked q10 _ _ 23 rfl (@Eq.refl Bool true)) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod G t))) q231 _ (@Tropic.Mag.plus q10 _ q84 _
                                                        (@Tropic.Mag.plus q10 _ q84 _ (Tropic.Mag.ofUnit _ _ q84 _ q64) _ (@Tropic.Mag.weak q10 _ q84 _ q48 _ q63 q17 _ q209 q210 q60 q235)) _ (@Tropic.Mag.plus q10 _ q84 _ q236 _ q238))
                                                        (@Tropic.checked q10 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q240) :) :); have q247 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                                                        (Tropic.X.D.small _ false _ false _ _ q122 q242) q246 :); have q265 := (fun (q13 : ¬Tropic.Cmp q10 q14 q17 q18) => have q254 := (Tropic.X.D.plus _ _ _ _ _ _ q247
                                                        (Tropic.X.D.small _ false _ false _ _ q166 q13) q253 :); have q263 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q227 q254 q258) q262 :); have q264 := (@Iff.mpr
                                                        (q15 = Scale.R.val q7) (Tropic.Good q10 false false q17) (Tropic.Op.eqSub q10 q15 q16) q263 :); (q1 (Iff.mpr (@RTrop.eq G q3 q7) q264) :) :); have q267 := (fun
                                                        (q8 : Tropic.Good q10 false false q12) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q265) q207 (Tropic.Step.prod_left q10 q12 q12 q18 rfl q8) :);
                                                        have q268 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) _ _ q63 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4)
                                                        (@mod G t))) q267 :); have q269 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q12 _ (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q12 _
                                                        (@Tropic.spot_intro q10 _ 0 q12 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 3 q18 23 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q14 q17 q18 (byContradiction q265) q207))) _
                                                        (@Tropic.Mag.weak q10 _ _ q14 q17 _ q209 q18 _ (@Tropic.spot_intro q10 _ 3 q18 23 rfl rfl) (byContradiction q265) q207 (Tropic.Mag.twoMark q10 (Scale.v G))) :);
                                                        have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ _ _ q135 _ q212) _ (Tropic.Mag.plus _ _ _ _ q268 _ q269) :);
                                                        have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ q271 _ _ q63 q272 q267 _ q270 q273 :); (Tropic.Mag.finish _ _ q274 :)
                                                      exact byContradiction q275)

end Tilt

set_option maxHeartbeats 4000000 in
/-- A legal rank profile with controlled increments. -/
theorem cone (t : Tilt G)
    (r : ℕˢ → ℕˢ → G.R) (hr : Legal r)
    (D e : G.R) (he : 0 ≤ e)
    (lo : ∀ i j, 0 ≤ r i j)
    (cap : ∀ j, r t.m j ≤ r t.m (2*t.m))
    (inc : ∀ i < t.m, ∀ j, 0 ≤ r (i+1) j - r i j ∧ r (i+1) j - r i j ≤ D)
    (step : ∀ i < t.m, ∀ j < 2*t.m,
      D/2 - e + (r (i+1) j - r i j)/2 ≤
        (r (i+1) (j+1) - r i (j+1)) + (r (i+1) (j+1) - r (i+1) j)) :
    t.M * (D - 2*e) - 4*t.B*D ≤ r t.m (2*t.m) := by
  let R (i : ℕˢ) := Scale.sum (fun j : HFin t.b => r (t.b+i) (2*i+hval j))
  have lR : Legal R := by unfold R; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto (HFin t.b) J)) (plot_proof fun i => Tilt.instSmallHFinB t)) (plot_fun fun J_1 r_2 x_1 a => Plot.app
    (Plot.app (hr J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty t.b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
    ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty 2) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r_2 J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t.b) J_1) ‹Plot x_1›)))))
  let c := t.B * (D - 2*e) - 3*D
  have drift (i) (hi : i < t.b*t.b) : c ≤ R (i+1) - R i := by
    have u : t.b + i < t.m := by exact add_lt_add_right hi _
    let v (j : ℕˢ) := r (t.b+i+1) (2*i+j) - r (t.b+i) (2*i+j)
    let w (j : ℕˢ) := v j * 3/2 + v (j+1)
    have lw : Legal w := by unfold w v; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Scale.legal_div_const 2 J) (Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J)
                              (Plot.app (Plot.app (hr J) (legal_auto (t.b + i + 1) J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                              (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * i)) J) ‹Plot x›)))) (Plot.app (Plot.app (hr J) (legal_auto (t.b + i) J)) (Transfer.Prog.plot_read
                              ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                              (fixed ℕ) Transfer.Prog.empty (2 * i)) J) ‹Plot x›))))) (legal_auto 3 J)))) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (hr J) (legal_auto (t.b + i + 1) J)) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * i)) J)
      (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
      (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 1 J))))))) (Plot.app (Plot.app (hr J) (legal_auto (t.b + i) J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * i)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
      (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 1 J)))))))
    have vb (j) : 0 ≤ v j ∧ v j ≤ D := inc _ u _
    have wb : w t.b - w 0 ≤ 3*D := by
      unfold w
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q4 := v (t.b + 1)
       let q5 := v t.b * 3 / 2 + q4 - (v 0 * 3 / 2 + v (0 + 1))
       have q6 := @Scale.instIsStrictOrderedRingR G
       let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
       have q8 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q7 (v t.b) 3 (v t.b * 3) rfl) (Tropic.Op.castRow q7 3)
       let q9 := Tropic.Op.sub q7 q5 (3 * D)
       have q10 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 0 (v t.b * 3) 79 rfl rfl
       have q11 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 1 (v t.b) 79 rfl rfl
       have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q8)
       have q13 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 79 rfl rfl) _ _ q10 _ _ (@Tropic.Op.scaleMul q7 _ _ _ 2 1 (@Tropic.Op.flipMul q7 _ _ _ (@Tropic.Op.divRow q7 _ _)) (@Tropic.Op.scaleInv q7 _ 0 1
         (@Tropic.Op.castRow q7 2)))
       have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
       have q15 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 7 (v 0 * 3 / 2) 79 rfl rfl
       have q16 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 5 (v 0 * 3) 79 rfl rfl
       have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
       have q18 := Tropic.Op.flipMul q7 (v 0 * 3) (Tropic.Op.inv q7 2) (v 0 * 3 / 2) (Tropic.Op.divRow q7 (v 0 * 3) 2)
       have q19 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q18 q17)
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q7 _ _ _ (@Tropic.spot_intro q7 _ 5 _ 79 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 79 rfl rfl) 1 3 (@Tropic.Op.scaleMul q7 _ _ _ 1 3 (@Tropic.Op.flipMul q7 _ _ _ rfl)
         (Tropic.Op.castRow q7 3))) _ q19
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 2 _ 79 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 3 q4 79 rfl rfl) _ _
         (@Tropic.spot_intro q7 _ 4 _ 79 rfl rfl) rfl) 2) _ q20
       have q22 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ q15 _ _ (@Tropic.spot_intro q7 _ 8 _ 79 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 9 _ 79 rfl rfl) rfl)) 2
       have q23 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 10 q5 79 rfl rfl
       have q24 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 9 (v 0 * 3 / 2 + v (0 + 1)) 79 rfl rfl
       have q25 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 4 (v t.b * 3 / 2 + q4) 79 rfl rfl
       have q26 := Tropic.Op.subRow q7 (v t.b * 3 / 2 + q4) (v 0 * 3 / 2 + v (0 + 1))
       have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
       have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q27 2) _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.rscale q7 _ _ _ (@Tropic.spot_intro q7 _ 11 _ 79 rfl rfl) D _ (@Tropic.spot_intro q7 _ 12 D 79 rfl rfl) 1 3
         (@Tropic.Op.scaleMul q7 _ D _ 1 3 rfl (Tropic.Op.castRow q7 3))) 2)
       have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q9 _ (@Tropic.spot_intro q7 _ 13 q9 79 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 11 _ 79 rfl rfl) q5 _ q23 (@Tropic.Op.subRow q7 q5 _))) 2
       have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 14 _ 79 rfl rfl) D _ (@Tropic.spot_intro q7 _ 12 D 79 rfl rfl) _ _ q11 (@Tropic.Op.subRow q7 _ D)) 4) _
         (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 15 _ 79 rfl rfl) D _ (@Tropic.spot_intro q7 _ 12 D 79 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 3 q4 79 rfl rfl) (@Tropic.Op.subRow q7 q4 D)) 2)
       have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q28) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
       have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q21) _ q31
       have q33 := Tropic.Lin.ofGood _ _ true q9 false _ _ q11 (And.left (vb t.b))
       have q34 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 6 (v 0) 79 rfl rfl
       have q35 := Tropic.Lin.ofGood _ _ true q9 false _ _ q34 (And.left (vb 0))
       have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 6)) q35 3
       have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 1)) q33 _ q36
       have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q32) _ q37
       have q39 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 8 (v (0 + 1)) 79 rfl rfl
       have q40 := Tropic.Lin.ofGood _ _ true q9 false _ _ q39 (And.left (vb (0 + 1)))
       have q41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 8)) q40 2
       have q42 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 14 (Tropic.Op.sub q7 (v t.b) D) 79 rfl rfl
       have q43 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (v t.b) D)) (Tropic.Op.leSub q7 (v t.b) D) (And.right (vb t.b))
       have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 14))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q42 q43) 4
       have q45 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 D)) (Tropic.Op.leSub q7 q4 D) (And.right (vb (t.b + 1)))
       have q46 := Tropic.spot_intro q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4))
                                             (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
         (fun h => v (0 + 1)) fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D)
         fun h => Tropic.Op.sub q7 q4 D))) }) 15 (Tropic.Op.sub q7 q4 D) 79 rfl rfl
       have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q45) 2
       have q48 := Tropic.Lin.plus _ _ _ _ _ q41 _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q47)
       have q52 := fun (q1 : ¬q5 ≤ 3 * D) => have q50 := (fun (q49 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q5 _) q49) :);
         (Tropic.Lin.finish q7 ({ base := 79, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => v t.b * 3) fun h => v t.b) (Tropic.fork q7 2 (fun h => v t.b * 3 / 2) fun h => q4)) (Tropic.fork q7 5
                                    (Tropic.fork q7 4 (fun h => v t.b * 3 / 2 + q4) fun h => v 0 * 3) (Tropic.fork q7 6 (fun h => v 0) fun h => v 0 * 3 / 2))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => v (0 + 1))
            fun h => v 0 * 3 / 2 + v (0 + 1)) (Tropic.fork q7 10 (fun h => q5) fun h => 3 * D)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => D) fun h => q9) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (v t.b) D) fun h =>
            Tropic.Op.sub q7 q4 D))) }) true q9 true (Tropic.Pack.spot (Nat.pow 79 13)) (@Tropic.spot_intro _ _ 13 _ 79 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 1)) 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 79 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 2)) (Tropic.Pack.spot
            (Nat.pow 79 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 79 6)) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 5)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 7)) (Tropic.Pack.spot (Nat.pow 79 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 10)) (Tropic.Pack.spot (Nat.pow 79 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 4))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 12)) 3))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 13)) (Tropic.Pack.spot (Nat.pow 79 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 79 14)) (Tropic.Pack.spot (Nat.pow 79 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 1)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 15))
            (Tropic.Pack.spot (Nat.pow 79 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 1)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 6)) 3))) (Tropic.Pack.plus
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 8)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 14))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15))) 2))))
            (Tropic.Lin.plus _ _ _ _ _ q38 _ q48) 1 (@Tropic.checked q7 _ _ 79 rfl rfl) q50 :)
       exact byContradiction q52)
    have o : t.B = G.res (hcard (HFin t.b)) := by rw [hcard_hFin]; rfl
    suffices t.B * (D - 2*e) ≤ R (i+1) - R i + (w t.b - w 0) by
      unfold c
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
       let q4 := Tilt.B t * (D - 2 * e) - 3 * D
       have q5 := @Scale.instIsStrictOrderedRingR G
       let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
       let q7 := Tropic.Op.sub q6 q4 (R (i + 1) - R i)
       have q8 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6
         (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))))) }) 0 q4 19 rfl rfl
       have q9 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6
         (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))))) }) 1 (3 * D) 19 rfl rfl
       have q10 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6
         (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))))) }) 2 (Tilt.B t * (D - 2 * e)) 19 rfl rfl
       have q11 := Tropic.Op.subRow q6 (Tilt.B t * (D - 2 * e)) (3 * D)
       have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 3 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 19 rfl rfl) q4 _ q8 (@Tropic.Op.subRow q6 q4 _))
       have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 5 _ 19 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzPlus q6 _ _
         (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 7 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 _ _ _
         (@Tropic.spot_intro q6 _ 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 7 _ 19 rfl rfl) _ _ q10 (@Tropic.Op.subRow q6 _ _)))
       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q14
       have q16 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6
         (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))))) }) 5 (Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) 19 rfl rfl
       have q17 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (w t.b - w 0) (3 * D))) (Tropic.Op.leSub q6 (w t.b - w 0) (3 * D)) wb
       have q18 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5
         (Tropic.fork q6 4 (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6
         (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))))) }) 8 (Tropic.Op.sub q6 (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0))) 19 rfl rfl
       have q19 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Tilt.B t * (D - 2 * e)) (R (i + 1) - R i + (w t.b - w 0)))) (@Tropic.Op.leSub q6 _ _) this
       have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q19)
       have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q20
       have q25 := fun (q1 : ¬q4 ≤ R (i + 1) - R i) => have q23 := (fun (q22 : Tropic.Good q6 true true q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q4 _) q22) :);
         (Tropic.Lin.finish q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => 3 * D) (Tropic.fork q6 2 (fun h => Tilt.B t * (D - 2 * e)) fun h => q7)) (Tropic.fork q6 5 (Tropic.fork q6 4
            (fun h => R (i + 1) - R i) fun h => Tropic.Op.sub q6 (w t.b - w 0) (3 * D)) (Tropic.fork q6 6 (fun h => w t.b - w 0) (Tropic.fork q6 7 (fun h => R (i + 1) - R i + (w t.b - w 0)) fun h => Tropic.Op.sub q6 (Tilt.B t * (D - 2 * e))
            (R (i + 1) - R i + (w t.b - w 0))))) }) true q7 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
            (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.plus
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) q21 0 (@Tropic.checked q6 _ _ 19 rfl rfl) q23 :)
       exact byContradiction q25)
    rw [o, ← lw.sum_step]
    unfold R
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (HFin t.b)), 1 * (D - 2 * e) ≤ r (t.b + (i + 1)) (2 * (i + 1) + hval i_1) - r (t.b + i) (2 * i + hval i_1) + (w (hval i_1 + 1) - w (hval i_1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Scale.small_hFinite _ _ (@Tilt.instSmallHFinB G t)
        have q2 := @Scale.Small.testable _ _ (@Tilt.instSmallHFinB G t)
        have q3 := @Scale.sum._proof_1 _ _ (@Tilt.instSmallHFinB G t)
        have q4 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q1 q2 (@Scale.instModMassCountOfLight _ _ _ q3)
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q6 := Sums.mul_right _ (D - 2 * e) (@Display.one _ _ _ _ _ _ q4)
        let q9 := HFin t.b
        have q15 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t.b
        have q23 := fun (q7 : Probe) (q8 : NSA.Obj.El q7.obj → NSA.Obj.El q9) (q10 : Plot q8) => have q11 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t.b + (i + 1)) q7 :); have q14 := (fun (q12 : NSA.Obj.El q7.obj) =>
          @instAddHy._proof_1 ℕ instAddNat (2 * (i + 1)) (hval (q8 q12)) :); have q16 := (@legal_auto _ _ _ q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * (i + 1))) q7 :); have q18 := (fun
          (q17 : NSA.Obj.El q7.obj) => @hval._proof_1 t.b (q8 q17) :); have q20 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q15 q19 q7) q10 :); have q21 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i =>
          hval (q8 i)) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q20) :); (Plot.app (Plot.app (hr q7) q11) (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q21) :)
        let q24 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q25 := @legal_fun (NSA.Obj.El q9) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn q9) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => r (t.b + (i + 1)) (2 * (i + 1) + hval i_1)) q23
        have q26 := @Tilt.instSmallHFinB G t
        let q27 := HMeasure.count (HFinset.univ q9)
        have q28 := @testable_sub _ (HFinset.pred (HFinset.univ q9)) q2
        have q29 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q28
        have q30 := @Scale.instModMassCountOfLight _ _ _ q3
        have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q9) Scale.sum (instSummatorRElReval q27) (fun i_1 => r (t.b + (i + 1)) (2 * (i + 1) + hval i_1)) q25
        have q45 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El q9) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t.b + i) q32 :); have q38 := (fun (q36 : NSA.Obj.El q32.obj) =>
          @instAddHy._proof_1 ℕ instAddNat (2 * i) (hval (q33 q36)) :); have q39 := (@legal_auto _ _ _ q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * i)) q32 :); have q41 := (fun
          (q40 : NSA.Obj.El q32.obj) => @hval._proof_1 t.b (q33 q40) :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q15 q19 q32) q34 :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i =>
          hval (q33 i)) q39 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q42) :); (Plot.app (Plot.app (hr q32) q35) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q43) :)
        have q46 := @legal_fun (NSA.Obj.El q9) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn q9) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => r (t.b + i) (2 * i + hval i_1)) q45
        have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q9) Scale.sum (instSummatorRElReval q27) (fun i_1 => r (t.b + i) (2 * i + hval i_1)) q46
        have q63 := fun (q48 : Probe) (q49 : NSA.Obj.El q48.obj → NSA.Obj.El q9) (q50 : Plot q49) => have q53 := (fun (q51 : NSA.Obj.El q48.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q49 q51)) 1 :); have q54 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q48 :); have q56 := (fun (q55 : NSA.Obj.El q48.obj) => @hval._proof_1 t.b (q49 q55) :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
          (@legal_auto _ _ _ q15 q19 q48) q50 :); have q58 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q49 i)) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q57) :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) 1 q48 :); have q60 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q59) :); have q61 := (Plot.app (@Scale.legal_sub G q48) (Plot.app (lw q48) q60) :);
          have q62 := (@Plot.app _ _ _ _ _ _ _ _ (lw q48) (fun i => hval (q49 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q57) :); (Plot.app q61 q62 :)
        have q64 := @legal_fun (NSA.Obj.El q9) (fun x => Scale.R G) (internalSpace Dyn) q24 (instLawElInternalSpaceDyn q9) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => w (hval i + 1) - w (hval i)) q63
        have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q9) Scale.sum (instSummatorRElReval q27) (fun i => w (hval i + 1) - w (hval i)) q64
        have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportCount q9 (HFinset.univ q9))
        have q67 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q6 (Sums.add _ (Sums.sub _ q31 q47) q65) True.intro q0))
    intro j
    have zj : 2*i+hval j+1 < 2*t.m := by
      unfold Tilt.m
      (suffices q0 : ∀ (x25 : ℕ), ∀ (capture : ℕ), (x25 < capture * capture) → ∀ (x28 : Fin capture), @LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * x25 + x28.val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (Nat.cast
         (nat_lit 2) * (capture + capture * capture)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q16 := 2 * i + hval j
          have q17 := @instAddHy._proof_1 ℕ instAddNat (2 * i) (hval j)
          let q28 := t.b + t.b * t.b
          have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q41 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t.b q4) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat t.b t.b) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t.b * t.b) _ (fun i => q4 i * q4 i) q6 q7 :);
            have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q40 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q2 (q10.run i) < q4 (q10.run i) * q4 (q10.run i)) => have q38 := (fun
            (q12 : Reidx q10.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q10.run (q12.run i)))) (q14 : Rep q12.stage j q13) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 i) _
            (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ i _ (@Rep.reidx q1 _ _ i q2 q3 q10) q12)) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * i) _ (fun i => Nat.cast 2 * q2 (q10.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ t.b _ (fun i => q4 (q10.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q10) q12) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin t.b) _ j _ q13 q20 q14 :);
            have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 t.b j) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q13 i).val) q19 q22 :);
            have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => Nat.cast 2 * q2 (q10.run (q12.run i)) + (q13 i).val) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q12.stage ℕ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 1) _ q25 :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q16 + 1) _ (fun i => Nat.cast 2 * q2 (q10.run (q12.run i)) + (q13 i).val + 1) (@Transfer.Prog.models_empty q12.stage) q26 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℕ (Nat.cast 2)) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat t.b (t.b * t.b)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q20 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat t.b t.b) _
            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q20 (Rep.reidx (Rep.reidx q5 q10) q12)))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => q4 (q10.run (q12.run i)) + q4 (q10.run (q12.run i)) * q4
            (q10.run (q12.run i))) q29 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q28) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q28) _ (fun i =>
            Nat.cast 2 * (q4 (q10.run (q12.run i)) + q4 (q10.run (q12.run i)) * q4 (q10.run (q12.run i)))) q27 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) =>
            q0 _ _ (q11 (q12.run q35)) (q13 q35) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.discharge _ _ (HFin t.b) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ t.b q4 q5 q10))) q38 :) :); (Transfer.dischargeProof _ _ _ hi _ q9 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
          exact Transfer.doneClose _ _ q45); clear i hi u v w lw vb wb j; intro i capture hi j)
      norm_num; omega
    have yj : 2*i+hval j < 2*t.m := by (suffices q0 : ∀ (x26 : ℕ), ∀ (capture : ℕ), ∀ (x28 : Fin capture), ∀ (x29 : ℕ), (@LT.lt ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * x26 + x28.val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
                                          (Nat.cast (nat_lit 2) * x29)) → Nat.cast (nat_lit 2) * x26 + x28.val < Nat.cast (nat_lit 2) * x29 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q12 := 2 * i
                                           let q13 := q12 + hval j
                                           have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q47 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t.b q4) => have q45 := (fun
                                             (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q4 (q6.run i))) (q8 : Rep q6.stage j q7) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 i) _
                                             (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _))
                                             (@Rep.reidx q1 _ _ i q2 q3 q6)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Nat.cast 2 * q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) q14 :);
                                             have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t.b _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :);
                                             have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin t.b) _ j _ q7 q16 q8 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 t.b j) _ q17 :);
                                             have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 i).val) q15 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12
                                             (hval j)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => Nat.cast 2 * q2 (q6.run i) + (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q20 :);
                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q21 (@Transfer.tr_std q6.stage ℕ 1) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instAddHy._proof_1 ℕ instAddNat q13 1) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q13 + 1) _ (fun i => Nat.cast 2 * q2 (q6.run i) + (q7 i).val + 1)
                                             (@Transfer.Prog.models_empty q6.stage) q23 :); have q43 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q6.stage (Tilt.m t) q9) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q9 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage)
                                             (@Transfer.tr_std _ ℕ _)) q10) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q9 i) q24 q25 :);
                                             have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q42 := (fun (q28 : Reidx q6.stage) (q29 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * q2 (q6.run (q28.run i)) + (q7
                                             (q28.run i)).val + 1 < Nat.cast 2 * q9 (q28.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ i _ (@Rep.reidx q1 _ _ i q2 q3 q6) q28)) :);
                                             have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Nat.cast 2 * q2 (q6.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q30 :);
                                             have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 t.b j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                             (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ t.b _ (Rep.reidx q5 q6) q28)) (@Rep.reidx _ _ _ j q7 q8 q28)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                             (hval j) _ (fun i => (q7 (q28.run i)).val) q31 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 (hval j)) _ q33 :);
                                             have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => Nat.cast 2 * q2 (q6.run (q28.run i)) + (q7 (q28.run i)).val) (@Transfer.Prog.models_empty q28.stage) q34 :);
                                             have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                             (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ q9 q10 q28)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
                                             Nat.cast 2 * q9 (q28.run i)) q35 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ _ _ _ (q29 q39) :);
                                             (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ zj _ q27 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q6.stage Type ℕ) q43 :) :); (Transfer.discharge _ _ (HFin t.b) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
                                             (@Transfer.Prog.models_empty q1) q5)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
                                           exact Transfer.doneClose _ _ q51); clear i hi u v w lw vb wb j zj; intro i capture j capture zj); omega
    unfold w v
    rw [← add_assoc t.b, show 2*(i+1)+hval j = 2*i+hval j+1+1 by ring]
    simp only [← add_assoc]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := 2 * i + hval j
     let q4 := q3 + 1
     let q5 := q4 + 1
     let q6 := t.b + i
     let q7 := r q6 q3
     let q8 := q6 + 1
     let q9 := 2 * i + hval j + 1
     let q10 := r q8 q9 - r q6 q9
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q12 := q9 + 1
     let q13 := r q8 q3
     let q14 := q13 - q7
     let q15 := r (t.b + i + 1) q5 - q7 + (q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10))
     have q16 := @Scale.instIsStrictOrderedRingR G
     let q17 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q16 }
     have q18 := Tropic.Op.scaleMul q17 2 e (2 * e) 1 2 rfl (Tropic.Op.castRow q17 2)
     let q19 := Tropic.Op.sub q17 (1 * (D - 2 * e)) q15
     let q20 := r q8 q4
     let q21 := q20 - r q6 q4
     let q22 := r q8 q5
     have q23 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 0 (2 * e) 151 rfl rfl
     have q24 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 1 e 151 rfl rfl
     have q25 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q24 _ _ q18) 2
     have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 2 _ 151 rfl rfl) _ _ q23 D _ (@Tropic.spot_intro q17 _ 3 D 151 rfl rfl) (@Tropic.Op.subRow q17 D _))) 2
     have q27 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 4 (1 * (D - 2 * e)) 151 rfl rfl
     have q28 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 2 (D - 2 * e) 151 rfl rfl
     have q29 := Tropic.Op.scaleMul _ (Tropic.Step.one q17) (D - 2 * e) (1 * (D - 2 * e)) _ _ rfl (Tropic.Op.oneRow q17)
     have q30 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ q29)
     have q31 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzTimes _ _ _ q30 2)
     have q32 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 10 (q10 * 3 / 2) 151 rfl rfl
     have q33 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 8 (q10 * 3) 151 rfl rfl
     have q34 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q17 2)
     have q35 := Tropic.Op.flipMul q17 (q10 * 3) (Tropic.Op.inv q17 2) (q10 * 3 / 2) (@Tropic.Op.divRow q17 _ _)
     have q36 := Tropic.Lin.rscale _ _ _ _ q32 _ _ q33 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q35 q34)
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q17 _ _ _ (@Tropic.spot_intro q17 _ 8 _ 151 rfl rfl) q10 _ (@Tropic.spot_intro q17 _ 9 q10 151 rfl rfl) 1 3 (@Tropic.Op.scaleMul q17 _ q10 _ 1 3
       (@Tropic.Op.flipMul q17 q10 _ _ rfl) (@Tropic.Op.castRow q17 3))) _ q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 5 _ 151 rfl rfl) q7 _ (@Tropic.spot_intro q17 _ 6 q7 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 7 _ 151 rfl rfl)
       (@Tropic.Op.subRow q17 _ q7)) 2) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q31) _ q38
     have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ q32 _ _ (@Tropic.spot_intro q17 _ 11 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 12 _ 151 rfl rfl) rfl)) 2
     have q41 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 13 q14 151 rfl rfl
     have q42 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 6 q7 151 rfl rfl
     have q43 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 14 q13 151 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 (Tropic.Op.subRow q17 q13 q7)
     have q45 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) 2
     have q46 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q17 _ _ _ (@Tropic.spot_intro q17 _ 15 _ 151 rfl rfl) q14 _ q41 1 3 (@Tropic.Op.scaleMul q17 _ q14 _ 1 3 (@Tropic.Op.flipMul q17 q14 _ _ rfl) (@Tropic.Op.castRow q17 3)))
     have q47 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
     have q48 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 16 (q14 * 3 / 2) 151 rfl rfl
     have q49 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 15 (q14 * 3) 151 rfl rfl
     have q50 := Tropic.Op.flipMul q17 (q14 * 3) (Tropic.Op.inv q17 2) (q14 * 3 / 2) (@Tropic.Op.divRow q17 _ _)
     have q51 := Tropic.Lin.rscale _ _ _ _ q48 _ _ q49 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q50 q34)
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ q48 q10 _ (@Tropic.spot_intro q17 _ 9 q10 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 17 _ 151 rfl rfl) rfl) 2)
     have q53 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 5 (r (t.b + i + 1) q5 - q7) 151 rfl rfl
     have q54 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 18 (q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) 151 rfl rfl
     have q55 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 19 q15 151 rfl rfl
     have q56 := Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 (@Eq.refl (Scale.R G) q15)
     have q57 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q56) 2
     have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 18 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 17 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 12 _ 151 rfl rfl)
       (@Tropic.Op.subRow q17 _ _)) 2) _ q57
     have q59 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q58)
     have q60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ q19 _ (@Tropic.spot_intro q17 _ 20 q19 151 rfl rfl) q15 _ q55 _ _ q27 (@Tropic.Op.subRow q17 _ q15))) 2
     have q61 := Tropic.Op.flipMul q17 D (Tropic.Op.inv q17 2) (D / 2) (Tropic.Op.divRow q17 D 2)
     have q62 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 21 (D / 2) 151 rfl rfl
     have q63 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 3 D 151 rfl rfl
     have q64 := Tropic.Lin.rscale _ _ _ _ q62 _ _ q63 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q61 q34)
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q64 2) _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 22 _ 151 rfl rfl) e _ q24 _ _ q62 (@Tropic.Op.subRow q17 _ e)) 4)
     have q66 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q17 _ 23 _ 151 rfl rfl) _ _ q41 _ _ (@Tropic.Op.scaleMul q17 _ q14 _ 2 1 (@Tropic.Op.flipMul q17 q14 _ _ (@Tropic.Op.divRow q17 q14 _)) q34)
     have q67 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 22 (D / 2 - e) 151 rfl rfl
     have q68 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 23 (q14 / 2) 151 rfl rfl
     have q69 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 24 (D / 2 - e + q14 / 2) 151 rfl rfl
     have q70 := Tropic.Lin.radd _ _ _ _ q67 _ _ q68 _ _ q69 (@Eq.refl (Scale.R G) (D / 2 - e + q14 / 2))
     have q71 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q70) 2
     have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 25 _ 151 rfl rfl) q13 _ q43 _ _ (@Tropic.spot_intro q17 _ 26 _ 151 rfl rfl) (@Tropic.Op.subRow q17 _ q13))) 2
     have q73 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q72)
     have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q65) _ q73
     have q75 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 29 (q21 / 2) 151 rfl rfl
     have q76 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 9 q10 151 rfl rfl
     have q77 := Tropic.Op.scaleMul _ _ _ _ _ _ (@Tropic.Op.flipMul q17 q10 _ _ (@Tropic.Op.divRow q17 q10 _)) q34
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 28 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 27 _ 151 rfl rfl) _ _ q69 (@Tropic.Op.subRow q17 _ _)) 2) _
       (Tropic.Lin.rscale _ _ _ _ q75 _ _ q76 _ _ q77)
     have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ q10 _ (@Tropic.spot_intro q17 _ 9 q10 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 25 _ 151 rfl rfl) _ _
       (@Tropic.spot_intro q17 _ 27 _ 151 rfl rfl) rfl) 2) _ q78
     have q80 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ q67 _ _ q75 _ _ (@Tropic.spot_intro q17 _ 30 _ 151 rfl rfl) rfl)) 2
     have q81 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 31 (q22 - q20) 151 rfl rfl
     have q82 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 26 (r q8 q9) 151 rfl rfl
     have q83 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 7 (r (t.b + i + 1) q5) 151 rfl rfl
     have q84 := Tropic.Op.subRow q17 (r (t.b + i + 1) q5) (r q8 q9)
     have q85 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q81 _ _ q82 _ _ q83 q84)
     have q86 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzTimes _ _ _ q85 2)
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 11 _ 151 rfl rfl) _ _ q81 _ _ (@Tropic.spot_intro q17 _ 32 _ 151 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q17 _ _
       (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 33 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 32 _ 151 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 30 _ 151 rfl rfl) (@Tropic.Op.subRow q17 _ _)) 2)
     have q88 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q87)
     have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q59) _ (Tropic.Lin.rzPlus _ _ _ q74 _ q88)
     have q90 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (@Tropic.Op.leSub q17 _ _) (step _ u _ yj)
     have q91 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 28 (Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13))) 151 rfl rfl
     have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 28))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q91 q90) 2
     have q93 := @Iff.mp _ (Tropic.Good q17 true true (Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20)))) (@Tropic.Op.leSub q17 _ _) (step _ u _ zj)
     have q94 := Tropic.spot_intro q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                            (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11
                                            (Tropic.fork q17 9 (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                            q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
       (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
       (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
       (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
       (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) 33 (Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))) 151 rfl rfl
     have q95 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 33))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q94 q93) 2
     have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q89) _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q95)
     have q101 := fun (q1 : ¬1 * (D - 2 * e) ≤ q15) => have q99 := (fun (q97 : Tropic.Good q17 true true q19) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q17 _ q15) q97) :);
       (Tropic.Lin.finish q17 ({ base := 151, env := Tropic.fork q17 16 (Tropic.fork q17 7 (Tropic.fork q17 3 (Tropic.fork q17 1 (Tropic.fork q17 0 (fun h => 2 * e) fun h => e) (Tropic.fork q17 2 (fun h => D - 2 * e) fun h => D))
                                   (Tropic.fork q17 5 (Tropic.fork q17 4 (fun h => 1 * (D - 2 * e)) fun h => r (t.b + i + 1) q5 - q7) (Tropic.fork q17 6 (fun h => q7) fun h => r (t.b + i + 1) q5))) (Tropic.fork q17 11 (Tropic.fork q17 9
                                   (Tropic.fork q17 8 (fun h => q10 * 3) fun h => q10) (Tropic.fork q17 10 (fun h => q10 * 3 / 2) fun h => r q8 q12 - r q6 q12)) (Tropic.fork q17 13 (Tropic.fork q17 12 (fun h =>
                                   q10 * 3 / 2 + (r q8 q12 - r q6 q12)) fun h => q14) (Tropic.fork q17 14 (fun h => q13) (Tropic.fork q17 15 (fun h => q14 * 3) fun h => q14 * 3 / 2))))) (Tropic.fork q17 24 (Tropic.fork q17 20
          (Tropic.fork q17 18 (Tropic.fork q17 17 (fun h => q14 * 3 / 2 + q10) fun h => q10 * 3 / 2 + (r q8 q12 - r q6 q12) - (q14 * 3 / 2 + q10)) (Tropic.fork q17 19 (fun h => q15) fun h => q19)) (Tropic.fork q17 22 (Tropic.fork q17 21
          (fun h => D / 2) fun h => D / 2 - e) (Tropic.fork q17 23 (fun h => q14 / 2) fun h => D / 2 - e + q14 / 2))) (Tropic.fork q17 28 (Tropic.fork q17 26 (Tropic.fork q17 25 (fun h => q20 - q13) fun h => r q8 q9) (Tropic.fork q17 27
          (fun h => q21 + (q20 - q13)) fun h => Tropic.Op.sub q17 (D / 2 - e + q14 / 2) (q21 + (q20 - q13)))) (Tropic.fork q17 30 (Tropic.fork q17 29 (fun h => q21 / 2) fun h => D / 2 - e + q21 / 2) (Tropic.fork q17 31 (fun h => q22 - q20)
          (Tropic.fork q17 32 (fun h => q22 - r q6 q5 + (q22 - q20)) fun h => Tropic.Op.sub q17 (D / 2 - e + q21 / 2) (q22 - r q6 q5 + (q22 - q20))))))) }) true q19 true (Tropic.Pack.spot (Nat.pow 151 20))
          (@Tropic.spot_intro _ _ 20 _ 151 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 2)) (Tropic.Pack.spot
          (Nat.pow 151 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 3))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 151 2)) 1)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 5)) (Tropic.Pack.spot (Nat.pow 151 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 151 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 9)) 3))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 151 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 8)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 151 10)) (Tropic.Pack.spot (Nat.pow 151 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 12))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 151 13)) (Tropic.Pack.spot (Nat.pow 151 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 14))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 15)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 13)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 16)) 2) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 15)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 16)) (Tropic.Pack.spot (Nat.pow 151 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 151 17)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 18)) (Tropic.Pack.spot (Nat.pow 151 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 12)))) 2)
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 5)) (Tropic.Pack.spot (Nat.pow 151 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 19))))) 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 20)) (Tropic.Pack.spot (Nat.pow 151 19))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 151 4))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 21)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 3)) 1))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 22)) (Tropic.Pack.spot (Nat.pow 151 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 21)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 23)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 151 22)) (Tropic.Pack.spot (Nat.pow 151 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 24))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 151 25)) (Tropic.Pack.spot (Nat.pow 151 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 26))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 151 9)) (Tropic.Pack.spot (Nat.pow 151 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 27)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 28))
          (Tropic.Pack.spot (Nat.pow 151 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 24)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 151 29)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 151 9)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 22)) (Tropic.Pack.spot (Nat.pow 151 29))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 151 30))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 31)) (Tropic.Pack.spot (Nat.pow 151 26))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 151 7))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 11)) (Tropic.Pack.spot (Nat.pow 151 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 32)))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 151 33)) (Tropic.Pack.spot (Nat.pow 151 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 30)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 28))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 151 33))) 2))) q96 1 (@Tropic.checked q17 _ _ 151 rfl rfl) q99 :)
     exact byContradiction q101)
  have := Scale.small_hFin (show G.Mod (↑(t.b*t.b)) by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Hy ℝ) := hnatCast (t.b * t.b)
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        let q6 := Tropic.Step.two q5
                                                        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q8 := Tropic.Step.one q5
                                                        have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                        have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                                        have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                                          (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                                                        have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _
                                                          (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                                                        have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                                                        have q19 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q15) q18
                                                        let q20 : (Hy ℝ) := hnatCast t.b
                                                        let q21 := q20 * q20
                                                        have q22 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) 0 q8 13 rfl rfl
                                                        have q23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q22)
                                                        let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                        let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q25
                                                        have q27 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q20 _ _ _ 1 1 q10
                                                        have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                        have q29 := Tropic.X.NF.mul q5 q20 q20 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps
                                                          (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                          (Tropic.X.NF.setup q5)))) q26 rfl (Tropic.X.NF.atom q5 q20) (Tropic.X.NF.atom q5 q20) q28
                                                        have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q32 := Tropic.Op.aliasEq q5 q2 q21 (Cash.NSARules.nat_mul t.b t.b)
                                                        have q33 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q25
                                                        have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                        have q35 := Tropic.X.NF.scale q5 q21 q2 q26 q26 0 1 0 0 rfl q32 q29 q34
                                                        have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q40 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) 2 q20 13 rfl rfl
                                                        have q41 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) 3 q21 13 rfl rfl
                                                        have q43 := Tropic.Mag.ofUnit q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) (Scale.v G)
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q23
                                                        have q58 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) 1 q2 13 rfl rfl
                                                        have q59 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => q20) fun h => q21) }) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                        have q61 := fun (q1 : ¬Scale.Mod G q2) => have q39 := (fun (q24 : Tropic.Good q5 false false q21) => have q30 := (Tropic.X.D.good q5 true q2 true q21 q26 q29
                                                          (Tropic.Step.of_zero q5 q21 true q24) :); have q37 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q30 q31) q35 q36 :); have q38 := (Tropic.Step.sign_zero q5 q2
                                                          (trop_hnatCast (t.b * t.b)) q37 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q38 :) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ q40 _ _ q40 _ _ q41 (@Eq.refl (Hy ℝ) q21) q39 :);
                                                          have q44 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q42 :); have q49 := (fun (q45 : Tropic.Good q5 false false q20) => have q46 := (Tropic.Step.of_zero q5 q21 true
                                                          (Tropic.Step.prod_left q5 q20 q20 q21 rfl q45) :); have q47 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q5 true q2 true q21 q26 q29 q46) q31 :);
                                                          have q48 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (t.b * t.b)) (Tropic.X.D.doneNeg _ _ _ _ _ q47 q35 q36) :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q48 :) :);
                                                          have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q22 (@Tilt.mod G t) q49 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q54 := (fun (q51 : ¬Tropic.Cmp q5 q6 q2 q21) =>
                                                          have q52 := (Tropic.X.D.small q5 false q2 false q21 q26 q29 q51 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 (Tropic.X.D.donePos _ _ _ _ q52 q35) :) :);
                                                          have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) _ _ q41 (byContradiction q54) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5
                                                          (Scale.v G)) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) _ q56 :);
                                                          have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q58 q1 q19 _ q57 q59 :); (Tropic.Mag.finish _ _ q60 :)
                                                        exact byContradiction q61))
  have o : t.B*t.B = G.res (hcard (HFin (t.b*t.b))) := by
    rw [hcard_hFin]
    unfold Tilt.B
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast t.b
     let q3 := Scale.res G q2
     let q4 := q3 * q3
     let q5 : (Hy ℝ) := hnatCast (t.b * t.b)
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Scale.R.val q3
     let q10 := q2 - q9
     let q12 := Tropic.Step.two q8
     let q13 := q9 * q9
     let q14 := Scale.R.val (Scale.res G q5)
     let q15 := Tropic.Op.sub q8 q13 q14
     let q16 := Tropic.Op.mul q8 q10 q10
     let q17 := q2 * q2
     have q18 := Tropic.Op.aliasEq q8 q5 q17 (Cash.NSARules.nat_mul t.b t.b)
     have q19 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q20 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 1 q19
     have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
     let q23 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q24 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q23
     have q25 := Tropic.X.NF.mul q8 q2 q2 q17 q22 q22 q24 rfl (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q2) q21
     have q26 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q23
     have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := Tropic.X.NF.scale q8 q17 q5 q24 q24 0 1 0 0 rfl q18 q25 q27
     have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q24
     have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q30 q29
     have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q14) q28 (Tropic.X.NF.atom q8 q14) q31
     let q34 := q5 - q14
     let q36 := Tropic.Step.one q8
     have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
     have q41 := Tropic.X.NF.scale q8 q36 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q40
     have q44 := fun (q37 : ¬Tropic.Cmp q8 q12 2 q36) => have q39 := (Tropic.X.D.small _ false _ false q36 _ (Tropic.X.NF.one q8) q37 :); have q42 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q39 q40) q41 :);
       (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q42) :)
     have q47 := fun (q45 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q45)
     have q48 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q44) q47
     let q49 := Tropic.Op.mul q8 q9 q10
     have q50 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) 1 q36 25 rfl rfl
     have q51 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q50)
     have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := Tropic.Mag.ofUnit q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) (Scale.v G)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) q51
     have q66 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) 6 q2 25 rfl rfl
     have q67 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) 7 q17 25 rfl rfl
     have q77 := fun (q35 : ¬Tropic.Cmp q8 (Scale.v G) q5 q36) => have q58 := (fun (q52 : Tropic.Good q8 false false q2) => have q53 := (Tropic.Step.of_zero q8 q17 true (Tropic.Step.prod_left q8 q2 q2 q17 rfl q52) :);
       have q55 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q8 true q5 true q17 q24 q25 q53) q54 :); have q57 := (Tropic.Step.sign_zero q8 q5 (trop_hnatCast (t.b * t.b)) (Tropic.X.D.doneNeg _ _ _ _ _ q55 q28 q56) :);
       (Tropic.Step.cmp_z _ _ _ _ q35 q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 6 q2 25 rfl rfl) _ _ q50 (@Tilt.mod G t) q58 (Tropic.Mag.rootMark q8 (Scale.v G)) :);
       have q61 := (Tropic.Mag.times _ _ _ _ q59 2 :); have q65 := (fun (q62 : Tropic.Good q8 false false q17) => have q63 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q8 _ q5 q24 _ (@Tropic.X.D.good q8 _ q5 _ q17 q24 q25
       (@Tropic.Step.of_zero q8 q17 _ q62)) q54) q28 q56 :); have q64 := (Tropic.Step.sign_zero q8 q5 (trop_hnatCast (t.b * t.b)) q63 :); (Tropic.Step.cmp_z _ _ _ _ q35 q64 :) :); have q68 := (Tropic.Mag.ofMul _ _ _ _ q66 _ _ q66 _ _ q67
       (@Eq.refl (Hy ℝ) q17) q65 :); have q72 := (fun (q69 : ¬Tropic.Cmp q8 q12 q5 q17) => have q70 := (Tropic.X.D.small q8 false q5 false q17 q24 q25 q69 :); (Tropic.Step.cmp_z _ _ _ _ q35 (Tropic.X.D.donePos _ _ _ _ q70 q28) :) :);
       have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 q5 25 rfl rfl) _ _ q67 (byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q74 := (Tropic.Mag.ofUnit _ _
       (Scale.v G) _ q68 :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) _ (Tropic.Mag.plus _ _ _ _ q74 _ q73) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q36 25 rfl rfl) _ _
       (@Tropic.spot_intro q8 _ 5 q5 25 rfl rfl) q35 q48 _ q75 (@Tropic.checked q8 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
     have q78 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (byContradiction q77)
     have q79 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q36 q34) (@Iff.refl _) q78
     have q83 := Tropic.X.G.sub _ _ q13 _ _ (XRTrop.val G q4) (XRTrop.val G (Scale.res G q5)) (Tropic.Op.subRow q8 q13 q14)
     have q84 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                           (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) 2 q15 25 rfl rfl
     have q86 := Tropic.Mag.rootMark q8 (Scale.v G)
     have q91 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q9 _ _ _ 1 1 q19
     have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q91 rfl
     have q93 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
     have q94 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q9 _ _ _ 1 q93
     have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     let q96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
     have q97 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q96)
     have q98 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q92 q95 q97
     have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q22
     have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q100 q99
     have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q9) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q9) q101
     have q103 := Tropic.X.NF.mul _ q9 q10 q49 _ _ _ (@Eq.refl (Hy ℝ) q49) (Tropic.X.NF.atom q8 q9) q102 q98
     have q111 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                            (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) 8 q9 25 rfl rfl
     have q112 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                            (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h =>
       q49))) }) 9 q13 25 rfl rfl
     have q123 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q96
     have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q123 rfl
     have q125 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
     have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q125 (@Eq.refl Bool true)
     have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q96)
     have q128 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q126 q124 q127
     have q130 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
     have q131 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q9 _ _ _ 1 q130
     have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q131 rfl
     have q133 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q96) q24
     have q134 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q132 q21 q133
     have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     have q136 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
     have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q96)
     have q138 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q135 q136 q137
     have q139 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q96 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q140 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q24
     have q141 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q96)
     have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q140 q139 q141
     have q143 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q138 q134 q142
     have q144 := Tropic.X.NF.mul _ _ _ q16 _ _ _ rfl q102 q102 q143
     have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q147 q54 q146
     have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q148 q145 q146
     have q151 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q23)
     have q153 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q151 q152
     have q154 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q23))
     have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q153 q145 q154
     have q156 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     have q157 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q54 q156
     have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     have q159 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q157 q158
     have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     have q162 := Tropic.X.NF.mul q8 q9 q9 q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q9) q161
     have q163 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     have q164 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q30 q163
     have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q13 q14) q162 (Tropic.X.NF.atom q8 q14) q164
     have q174 := Tropic.spot_intro q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34)))
                                            (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h =>
       q49))) }) 0 q10 25 rfl rfl
     have q175 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q36 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@Tilt.mod G t))
     have q176 := Tropic.checked q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15) (Tropic.fork q8 3 (fun h => q16) fun h => q34))) (Tropic.fork q8 7
       (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h => q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
       (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))))) 25 rfl rfl
     have q178 := fun (q1 : ¬q4 = Scale.res G q5) => have q82 := (fun (q80 : Tropic.Good q8 false false q15) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 (Scale.res G q5)) (@Iff.mpr _ _ (Tropic.Op.eqSub q8 q13 q14) q80)) :);
       have q85 := (Tropic.X.G.lower _ _ _ q83 rfl q82 :); have q87 := (Tropic.Mag.weak q8 ({ base := 25, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q36) (Tropic.fork q8 2 (fun h => q15)
                                                                                                (Tropic.fork q8 3 (fun h => q16) fun h => q34))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q2) fun h =>
       q17)) (Tropic.fork q8 8 (fun h => q9) (Tropic.fork q8 9 (fun h => q13) fun h => q49))) }) (Scale.v G) (Scale.v G) q36 (Tropic.Pack.spot (Nat.pow 25 1)) q50 q15 (Tropic.Pack.spot (Nat.pow 25 2)) q84 q85 q48 q86 :); have q90 := (fun
       (q33 : Tropic.Cmp q8 q12 q15 q34) => have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.weak q8 _ _ q12 q15 _ q84 q34 _ (@Tropic.spot_intro q8 _ 4 q34 25 rfl rfl) q33 q82 (Tropic.Mag.twoMark q8 (Scale.v G))) :);
       have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q34 25 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 1 _ 25 rfl rfl) q79 (Tropic.Step.cmp_link _ _ _ _ q33 q82) _ q88 (@Tropic.checked q8 _ _ 25 rfl rfl) :);
       (Tropic.Mag.finish _ _ q89 :) :); have q122 := (fun (q104 : Tropic.Cmp q8 q12 q15 q49) => have q107 := (fun (q105 : Tropic.Good q8 false false q10) => Tropic.Step.cmp_link _ _ _ _ q104 q82
       (Tropic.Step.prod_right q8 q9 q10 q49 rfl q105) :); have q110 := (fun (q108 : Tropic.Good q8 false false q9) => Tropic.Step.cmp_link _ _ _ _ q104 q82 (Tropic.Step.prod_left q8 q9 q10 q49 rfl q108) :);
       have q113 := (Tropic.Mag.ofMul _ _ _ _ q111 _ _ q111 _ _ q112 (@Eq.refl (Hy ℝ) q13) (Tropic.Step.prod_nz q8 q9 q9 q13 rfl q110 q110) :); have q114 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q113) :);
       have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.times q8 _ _ _ q87 2) :); have q116 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) _ _ q50 (@Iff.mp _ _ (@Iff.refl _)
       (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@Tilt.mod G t))) q107 :); have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ q13 _ q112 q36 _ q50 (@Tropic.X.G.upper q8 _ q13 (XRTrop.val G q4) rfl)
       (Tropic.Step.prod_nz q8 q9 q9 q13 rfl q110 q110) q86) _ q116 :); have q118 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q8 _ q9 _ q111 q10 _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) q49 _
       (@Tropic.spot_intro q8 _ 10 q49 25 (@Eq.refl (Hy ℝ) q49) rfl) (@Eq.refl (Hy ℝ) q49) (@Tropic.Step.cmp_link q8 q12 q15 q49 q104 q82)) :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q118 2) _
       (@Tropic.Mag.times q8 _ _ _ (@Tropic.Mag.weak q8 _ _ q12 q15 _ q84 q49 _ (@Tropic.spot_intro q8 _ 10 q49 25 (@Eq.refl (Hy ℝ) q49) rfl) q104 q82 (Tropic.Mag.twoMark q8 (Scale.v G))) 2) :); have q120 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q60 _ q115) _ (Tropic.Mag.plus _ _ _ _ q117 _ q119) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) _ _ q50 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
       (@Scale.res_approx G q2) (@Tilt.mod G t))) q107 _ q120 (@Tropic.checked q8 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :) :); have q129 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q103 q122) q128 :);
       have q168 := (fun (q11 : ¬Tropic.Cmp q8 q12 q15 q16) => have q150 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q144 q11) q149 :); have q160 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.small _ false _ false _ _ q32 q90) (Tropic.X.D.plus _ _ _ _ _ _ q129 q150 q155) q159 :); have q166 := (@Iff.mpr (Scale.R.val q4 = q14) (Tropic.Good q8 false false q15) (Tropic.Op.eqSub q8 q13 q14)
       (Tropic.X.D.donePos _ _ _ _ q160 q165) :); (q1 (Iff.mpr (@RTrop.eq G q4 (Scale.res G q5)) q166) :) :); have q170 := (fun (q6 : Tropic.Good q8 false false q10) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q168) q82
       (Tropic.Step.prod_left q8 q10 q10 q16 rfl q6) :); have q171 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) _ _ q50 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
       (@Tilt.mod G t))) q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofMul q8 _ q10 _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) q16 _
       (@Tropic.spot_intro q8 _ 3 q16 25 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q12 q15 q16 (byContradiction q168) q82))) _ (@Tropic.Mag.weak q8 _ _ q12 q15 _ q84 q16 _ (@Tropic.spot_intro q8 _ 3 q16 25 rfl rfl) (byContradiction q168) q82
       (Tropic.Mag.twoMark q8 (Scale.v G))) :); have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 _ _ _ q60 _ q87) _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) :);
       have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _ q174 _ _ q50 q175 q170 _ q173 q176 :); (Tropic.Mag.finish _ _ q177 :)
     exact byContradiction q178)
  have diag : t.B*t.B*c ≤ R (t.b*t.b) - R 0 := by
    rw [o, ← lR.sum_step]
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin (t.b * t.b))), 1 * c ≤ R (hval i + 1) - R (hval i) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
        have q2 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ (@Scale.small_hFinite _ _ this) (@Scale.Small.testable _ _ this) q1
        let q5 := HFin (t.b * t.b)
        have q13 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q21 := fun (q3 : Probe) (q4 : NSA.Obj.El q3.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q9 := (fun (q7 : NSA.Obj.El q3.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q4 q7)) 1 :); have q10 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q3 :); have q12 := (fun (q11 : NSA.Obj.El q3.obj) => @hval._proof_1 (t.b * t.b) (q4 q11) :); have q14 := (@legal_auto _ _ _ q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          ℕ) (fixed ℕ) Transfer.Prog.empty (t.b * t.b)) q3 :); have q15 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q14 q6 :); have q16 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q10
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q15) :); have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q3 :); have q18 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q16 q17) :);
          have q19 := (Plot.app (@Scale.legal_sub G q3) (Plot.app (lR q3) q18) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (lR q3) (fun i => hval (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q15) :); (Plot.app q19 q20 :)
        have q22 := @legal_fun (NSA.Obj.El q5) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q5) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => R (hval i + 1) - R
          (hval i)) q21
        have q23 := @Scale.small_hFinite _ _ this
        have q24 := @testable_sub _ (HFinset.pred (HFinset.univ q5)) (@Scale.Small.testable _ _ this)
        have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q5) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ q5))) (fun i => R (hval i + 1) - R (hval i)) q22
        have q27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q1 _ (@instSupportCount q5 (HFinset.univ q5))
        have q28 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.mul_right _ c (@Display.one _ _ _ _ _ _ q2)) q26 True.intro q0))
    intro i
    rw [one_mul]
    exact drift (hval i) (by (suffices q0 : ∀ (capture : ℕ) (i : Fin (capture * capture)), i.val < capture * capture from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 let q5 := t.b * t.b
                                 have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t.b q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat t.b t.b) _
                                   (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ q5 _ (fun i => q2 i * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q21 := (fun (q8 : Reidx q1)
                                   (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i) * q2 (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat t.b t.b) _
                                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ t.b q2 q3 q8))
                                   (@Rep.reidx q1 _ _ t.b q2 q3 q8)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i) * q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :);
                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q5) _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 i) _ q13 :);
                                   have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                   (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i) * q2 (q8.run i)) q15 q11 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2
                                   (q8.run q18)) (q9 q18) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin q5) _ _ q7 q21 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                 exact Transfer.doneClose _ _ q24); clear i; intro capture i); exact i.isLt)
  have low : t.B*t.B*c ≤ t.B * r t.m (2*t.m) := by
    apply diag.trans
    rw [show t.B = G.res (hcard (HFin t.b)) by rw [hcard_hFin]; rfl]
    unfold R
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin t.b)), r (t.b + t.b * t.b) (2 * (t.b * t.b) + hval i) - r (t.b + 0) (2 * 0 + hval i) ≤ 1 * r (Tilt.m t) (2 * Tilt.m t) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q3 := HFin t.b
        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t.b + t.b * t.b) q1 :); have q9 := (fun (q6 : NSA.Obj.El q1.obj) =>
          @instAddHy._proof_1 ℕ instAddNat (2 * (t.b * t.b)) (hval (q2 q6)) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * (t.b * t.b))) q1 :); have q13 := (fun
          (q12 : NSA.Obj.El q1.obj) => @hval._proof_1 t.b (q2 q12) :); have q14 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t.b) q1 :); have q15 := (Transfer.Prog.plot_push _ (fun ρ =>
          Fin ρ.2) q14 q4 :); have q16 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q11 (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q15) :);
          (Plot.app (Plot.app (hr q1) q5) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q16) :)
        have q19 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r (t.b + t.b * t.b)
          (2 * (t.b * t.b) + hval i)) q18
        have q20 := @Tilt.instSmallHFinB G t
        have q21 := @Scale.small_hFinite _ _ q20
        let q22 := HFinset.univ q3
        have q23 := @testable_sub _ (HFinset.pred q22) (@Scale.Small.testable _ _ q20)
        have q24 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q23
        have q25 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q20)
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q22)) (fun i => r (t.b + t.b * t.b) (2 * (t.b * t.b) + hval i)) q19
        have q41 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El q3) (q29 : Plot q28) => have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (t.b + 0) q27 :); have q33 := (fun (q31 : NSA.Obj.El q27.obj) =>
          @instAddHy._proof_1 ℕ instAddNat (2 * 0) (hval (q28 q31)) :); have q34 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * 0)) q27 :); have q36 := (fun
          (q35 : NSA.Obj.El q27.obj) => @hval._proof_1 t.b (q28 q35) :); have q37 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty t.b) q27 :); have q38 := (Transfer.Prog.plot_push _
          (fun ρ => Fin ρ.2) q37 q29 :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q28 i)) q34 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q38) :);
          (Plot.app (Plot.app (hr q27) q30) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q39) :)
        have q42 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => r (t.b + 0)
          (2 * 0 + hval i)) q41
        have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q22)) (fun i => r (t.b + 0) (2 * 0 + hval i)) q42
        have q44 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportCount q3 q22)
        have q45 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.sub _ q26 q43) (@Sums.mul_right _ _ _ _ _ _ _ _ (@Display.one _ _ _ _ _ _
          (@instDisplayRElRevalCountUnivModerateResHnatCastRealHcard q3 G q21 (@Scale.Small.testable _ _ q20) q25))) True.intro q0))
    intro j
    rw [one_mul]
    exact sub_le_self _ (lo ..) |>.trans (cap _)
  rw [t.MB]
  have h := (mul_le_mul_iff_right₀ t.B_pos).mp
    ((mul_assoc t.B t.B c) ▸ low)
  unfold c at h
  nlinarith only [h,mul_nonneg t.B_pos.le he]
