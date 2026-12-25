-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Band
public import OAI.NumberTheory.EllipticRank.Flux.Quiver

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Mesh

abbrev Coarse := HFin (EjN 6 + 1)
abbrev Fine := HFin (EjN 9 + 1)
abbrev Link := HFin (EjN 9)

instance : z.G.Small Link := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ _
                                                   let q2 : (Hy ℝ) := hnatCast (EjN 9)
                                                   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Ej 9
                                                   let q7 := Tropic.Step.one q5
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 50) q7) (@Iff.refl _) q3
                                                   have q9 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   let q10 := Tropic.Step.cost q5 q6
                                                   let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q10) (Tropic.fork q5 3 (fun h => Ej 50) fun h =>
                                                     q2)) }
                                                   let q12 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) (Scale.v z.G)
                                                   have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q12)
                                                   have q14 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                   have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
                                                   have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q15
                                                   let q17 := Tropic.Step.two q5
                                                   have q18 := Tropic.Mag.weak q5 q11 q12 q17 q6 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 9 2))
                                                     (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 q12)
                                                   have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q14 _ q18)
                                                   have q20 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                   have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q16 q9 _ q19 q20
                                                   have q22 := Tropic.Mag.joinOut _ _ _ _ q21 (@Tropic.Mag.forceOut q5 q11 q12 q6 q7 _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 3 _ 9 rfl rfl) q8 q9 _
                                                     (@Tropic.Mag.weak q5 q11 q12 _ _ _ (@Tropic.spot_intro q5 q11 3 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     (@Tropic.Mag.rightMark q5 q12 _ _ (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q11 _ 9 rfl rfl))
                                                   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl)
                                                   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q23) _ q14
                                                   let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                                                   have q30 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q29
                                                   have q31 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q30
                                                   have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q6) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q6) q31
                                                   have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@EjN_cast _))
                                                   have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28
                                                   have q37 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q26) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                     (⟨1, 0, 0⟩) q26) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q34 q27 q35
                                                   have q38 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q32 q33) q37
                                                   have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q36
                                                   have q42 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                     (⟨0, 1, 0⟩) q26) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q36 q27 q41
                                                   have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q52 := fun (q1 : ¬Scale.Mod z.G q2) => have q46 := (fun (q25 : ¬Tropic.Promo q5 true q2 q6) => have q40 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q2 _ q6 _
                                                     (Tropic.X.NF.atom q5 q6) q25) q39 :); have q44 := (Tropic.X.D.doneNeg q5 true q2 q36 q29 (Tropic.X.D.plus _ _ _ _ _ _ q40 q38 q42) (Tropic.X.NF.atom q5 q2) q43 :);
                                                     have q45 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 9)) q44 :); (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1 q45 :) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _
                                                     (Classical.byContradiction q46) :); have q48 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q11 4 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q47
                                                     (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :); have q49 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q18 _ q48) :);
                                                     have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 9 rfl rfl) q1 q9 _ q49 (@Tropic.checked q5 q11 _ 9 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q50) :)
                                                   exact Classical.byContradiction q52))
instance : z.G.Small Coarse := Scale.small_hFin (by rw [hnatCast_add,hnatCast_one]; (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1 _ _
                                                                                     let q2 : (Hy ℝ) := hnatCast (EjN 6)
                                                                                     let q3 := q2 + 1
                                                                                     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                     let q7 := Ej 6
                                                                                     let q8 := Tropic.Step.one q6
                                                                                     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q8) (@Iff.refl _) q4
                                                                                     have q10 := Tropic.Step.cmp_link q6 (Scale.v z.G) (Ej 50) q8 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                     let q11 := Tropic.Step.cost q6 q7
                                                                                     let q12 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q11)
                                                                                       (Tropic.fork q6 3 (fun h => Ej 50) fun h => q3)) }
                                                                                     let q13 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q7) (Scale.v z.G)
                                                                                     have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q13)
                                                                                     have q15 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q11 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                                                     have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                                                                     have q17 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q7 q8) (@Iff.refl _) q16
                                                                                     let q18 := Tropic.Step.two q6
                                                                                     have q19 := Tropic.Mag.weak q6 q12 q13 q18 q7 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q12 1 q7 9 rfl rfl) q11 (Tropic.Pack.spot
                                                                                       (Nat.pow 9 2)) (Tropic.spot_intro q6 q12 2 q11 9 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q6 q13)
                                                                                     have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 9 rfl rfl))) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q15 _ q19)
                                                                                     have q21 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                     have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q7 9 rfl rfl) q17 q10 _ q20 q21
                                                                                     have q23 := Tropic.Mag.joinOut _ _ _ _ q22 (@Tropic.Mag.forceOut q6 q12 q13 q7 q8 _ (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q6 q12 3 _ 9 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q6 q12 q13 _ _ _ (@Tropic.spot_intro q6 q12 3 _ 9 rfl rfl) q8 _
                                                                                       (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q13 _ _
                                                                                       (Tropic.Mag.rootMark q6 q13))) (@Tropic.checked q6 q12 _ 9 rfl rfl))
                                                                                     have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl)
                                                                                     have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q24) _ q15
                                                                                     let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                     have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Hy ℝ)
                                                                                       (Tropic.X.NF.setup q6)))
                                                                                     have q34 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q33
                                                                                     have q35 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q34
                                                                                     have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q7) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q7) q35
                                                                                     have q37 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q2 q7)) (Tropic.Op.eqSub q6 q2 q7) (EjN_cast 6)
                                                                                     have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q40 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q39 q34
                                                                                     let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                     have q43 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q42 q33
                                                                                     have q45 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q33 q42
                                                                                     have q46 := Tropic.X.NF.add _ q2 q8 q3 _ _ _ (@Eq.refl (Hy ℝ) q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.one q6) q45
                                                                                     have q53 := fun (q1 : ¬Scale.Mod z.G q3) => have q29 := (fun (q27 : Tropic.Cmp q6 q18 q3 q8) => have q28 := (Tropic.Mag.joinOut _ _ _ _ q23
                                                                                       (@Tropic.Mag.forceOut q6 q12 q13 _ q8 _ (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 4 q3 9 rfl rfl) q1 q10 _
                                                                                       (@Tropic.Mag.weak q6 q12 q13 q18 q3 _ (Tropic.spot_intro q6 q12 4 q3 9 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) q27
                                                                                       (@Tropic.Step.cmp_z q6 _ q3 q8 q1) (Tropic.Mag.twoMark q6 q13)) (@Tropic.checked q6 q12 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q28 :) :);
                                                                                       have q30 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q6) q29 :); have q48 := (fun (q26 : ¬Tropic.Cmp q6 q18 q3 q7) =>
                                                                                       have q38 := (Tropic.X.D.small q6 false q3 false q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q6 q7) q26 :);
                                                                                       have q41 := (Tropic.X.D.plus _ _ _ _ _ _ q38 (Tropic.X.D.good _ _ q3 _ _ _ q36 q37) q40 :); have q44 := (Tropic.X.D.plus q6 false q3 q42 q33
                                                                                       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q42 q33) q30 q41 q43 :); (Tropic.Step.cmp_z q6 (Scale.v z.G) q3 q8 q1
                                                                                       (Tropic.X.D.donePos _ _ _ _ q44 q46) :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 4 q3 9 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q6 q12 1 q7 9 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z q6 (Scale.v z.G) q3 q8 q1) (Tropic.Mag.twoMark q6 q13) :);
                                                                                       have q50 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q19 _ q49) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q6 q12 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q3 9 rfl rfl) q1 q10 _ q50 (@Tropic.checked q6 q12 _ 9 rfl rfl) :);
                                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q51) :)
                                                                                     exact Classical.byContradiction q53))

instance : Nonempty Link := by
  have h : 0 < EjN 9 := by exact_mod_cast (show (0 : ℝˢ) < EjN 9 by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : (Hy ℝ) := hnatCast (EjN 9)
                                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                     let q5 := Ej 0
                                                                     let q6 := Ej 9
                                                                     let q7 := Tropic.Op.sub q4 q2 q6
                                                                     let q8 := Tropic.Op.sub q4 q5 q6
                                                                     let q9 := Q 510000000
                                                                     let q10 := Tropic.Op.sub q4 q5 q9
                                                                     let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 4
                                                                       (Tropic.fork q4 3 (fun h => q8) fun h => q5) (Tropic.fork q4 5 (fun h => q10) fun h => q9)) }
                                                                     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q6 15 rfl rfl) _ _
                                                                       (Tropic.spot_intro q4 q11 4 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
                                                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 5 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q9 15 rfl rfl) _ _
                                                                       (Tropic.spot_intro q4 q11 4 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 q9)
                                                                     have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q6 15 rfl rfl) _ _
                                                                       (Tropic.spot_intro q4 q11 2 q2 15 rfl rfl) (Tropic.Op.subRow q4 q2 q6)
                                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q14
                                                                     have q21 := @Iff.mp _ (Tropic.Good q4 false false q7) (Tropic.Op.eqSub q4 q2 q6) (EjN_cast 9)
                                                                     have q22 := Tropic.Lin.ofGood q4 q11 true q9 false q7 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) (Tropic.Step.of_zero _ _ false q21)
                                                                     have q23 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q5 q6) (@And.left _ _ (@Ej_trigger _))
                                                                     have q24 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q11 3 q8 15 rfl rfl) q23
                                                                     have q25 := @Iff.mp _ (Tropic.Good q4 false false q10) (Tropic.Op.eqSub q4 q5 q9) (And.left (And.right (Ej_trigger 0)))
                                                                     have q26 := Tropic.Lin.ofGood q4 q11 true q9 false q10 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q11 5 q10 15 rfl rfl) (Tropic.Step.of_zero _ _ false q25)
                                                                     have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q24 (Tropic.Pack.spot (Nat.pow 15 5)) q26
                                                                     have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q22 _ q27
                                                                     have q30 := fun (q1 : ¬0 < q2) => have q18 := (fun (q17 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q17) :);
                                                                       have q19 := (Tropic.Lin.ofGood q4 q11 true q9 true q2 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q11 2 q2 15 rfl rfl) (Classical.byContradiction q18) :);
                                                                       have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q19 :);
                                                                       (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q28) 0
                                                                          (@Tropic.checked q4 q11 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _ (@Q_large _))) :)
                                                                     exact Classical.byContradiction q30))
  (suffices q0 : ∀ (capture : ℕ), 0 < capture → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (EjN 9) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty Link _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear h; intro capture h); exact ⟨⟨0,h⟩⟩

set_option maxHeartbeats 4000000 in
theorem tiny : hcard (Coarse ×ᵢ Fine) ≤ tinyHorizon := by
  have h : (hcard (Coarse ×ᵢ Fine) : ℝˢ) = ((EjN 6 : ℝˢ)+1)*((EjN 9 : ℝˢ)+1) := by
    (suffices q0 : ∀ (capture capture_1 : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (Nat.card (Prod (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (Fin
       (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture_1 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real
       (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast capture) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)
       (@Nat.cast Real Real.instNatCast capture_1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := EjN 6
        let q7 := EjN 9
        let q8 := hcard (ProdObj Coarse Fine)
        let q22 : (Hy ℝ) := hnatCast q4
        let q23 : (Hy ℝ) := hnatCast q7
        have q24 := @instMulHy._proof_1 ℝ Real.instMul (q22 + 1) (q23 + 1)
        have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q4 1) _
          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (q4 + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ Coarse _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q11 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q22 _ (fun i => Nat.cast (q2 i))
          (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q1 ℝ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q22 1) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q22 + 1) _ (fun i => Nat.cast (q2 i) + 1) (@Transfer.Prog.models_empty q1) q29 :); have q41 := (fun
          (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q7 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 ℕ _)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q7 + 1) _ (fun i => q5 i + 1)
          (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Fine _ (fun i => Fin
          (q5 i + 1)) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Coarse Fine) _ (fun i => Fin
          (q2 i + 1) × Fin (q5 i + 1)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj Coarse Fine)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q8 _ (fun i => Nat.card (Fin (q2 i + 1) × Fin (q5 i + 1))) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q20 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q23 _ (fun i => Nat.cast (q5 i)) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q33
          (@Transfer.tr_std q1 ℝ 1) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q23 1) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q23 + 1) _ (fun i => Nat.cast
          (q5 i) + 1) q30 q35 :); have q37 := (Transfer.tr_eq _ _ (hnatCast q8) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q36) :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 q38) (q5 q38) :); (Transfer.doneBase q1 _
          (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
        exact Transfer.doneClose _ _ q45); intro capture capture); simp
  apply tiny_of_cloud
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard (ProdObj Coarse Fine))
   let q3 := Cloud 2
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 1000000000000
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Cloud_growth _)))
   have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q13 : (Hy ℝ) := hnatCast (EjN 6)
   let q14 := q13 + 1
   let q15 : (Hy ℝ) := hnatCast (EjN 9)
   let q16 := q15 + 1
   let q17 := q14 * q16
   let q18 := Ej 6
   let q19 := Ej 9
   let q20 := Q 510000001
   let q21 := Tropic.Op.sub q5 q2 q3
   let q22 := Tropic.Op.sub q5 q13 q18
   let q23 := Tropic.Op.sub q5 q15 q19
   let q24 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q14) (Tropic.fork q5 3 (fun h => q16) fun h => q17)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q18) fun h => q18) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q19) (Tropic.fork q5 8 (fun h => q19) fun h => q20))))
                                      (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q20) fun h => q6) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 13 (fun h => q21) fun h =>
     q2))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Tropic.Op.sub q5 q2 q17) fun h => q13) (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q15) fun h => q23)))) }
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q24 13 q21 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 14 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
   have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q24 15 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 14 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q17)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
   have q34 := Tropic.spot_intro q5 q24 15 (Tropic.Op.sub q5 q2 q17) 19 rfl rfl
   have q35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q17) h)
   have q42 := fun (q40 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q3 true q40)
   let q43 := Tropic.Step.two q5
   let q45 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q20
   have q47 := Tropic.spot_intro q5 q24 5 (Tropic.Step.cost q5 q18) 19 rfl rfl
   have q48 := Tropic.Mag.leftMark q5 q45 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q18) q19) q20 (Tropic.Mag.rootMark q5 q45)
   have q49 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
   have q50 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q18 q7) (@Iff.refl _) q50
   have q52 := Tropic.Mag.weak q5 q24 q45 q43 q18 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q5 q24 6 q18 19 rfl rfl) (Tropic.Step.cost q5 q18) (Tropic.Pack.spot (Nat.pow 19 5)) q47 (Tropic.Step.cost_lb q5 q18)
     (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q5 q45)
   have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q47 q49) _ q52
   have q54 := Tropic.spot_intro q5 q24 7 (Tropic.Step.cost q5 q19) 19 rfl rfl
   have q55 := Tropic.Mag.marked _ _ _ _ _ q54 (@Tropic.Mag.rightMark q5 q45 _ q19 q48)
   have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q19 q7) (@Iff.refl _) q56
   have q58 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q5 q45)
   have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q13 _ (@Tropic.spot_intro q5 q24 16 q13 19 rfl rfl) q7 _ (@Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q14 _
     (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q22 _ (@Tropic.spot_intro q5 q24 17 q22 19 rfl rfl) q18 _ (Tropic.spot_intro q5 q24 6 q18 19 rfl rfl) q13 _
     (@Tropic.spot_intro q5 q24 16 q13 19 rfl rfl) (@Tropic.Op.subRow q5 q13 q18)))
   let q63 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q19) q20
   have q64 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q63)
   have q65 := Tropic.Mag.marked _ _ _ _ _ q54 (Tropic.Mag.rightMark _ _ _ _ q64)
   have q66 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q5 q19) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q5 q63)
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q15 _ (@Tropic.spot_intro q5 q24 18 q15 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q16 _
     (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q23 _ (@Tropic.spot_intro q5 q24 19 q23 19 rfl rfl) q19 _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) q15 _
     (@Tropic.spot_intro q5 q24 18 q15 19 rfl rfl) (@Tropic.Op.subRow q5 q15 q19)))
   have q76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl)
   have q77 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q76)
   have q91 := @Iff.mp _ (Tropic.Good q5 false false q23) (Tropic.Op.eqSub q5 q15 q19) (EjN_cast 9)
   have q92 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q5 q24 19 q23 19 rfl rfl) q91
   have q99 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q20 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 q63 _ q20 (Tropic.Mag.rootMark q5 q63))
   have q101 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q102 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000000) q20 q7) (@Iff.refl _) (Q_gap q101)
   have q103 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 9 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q102) (Tropic.Mag.twoMark q5 q63)
   have q104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q76) _ (Tropic.Mag.plus _ _ _ _ q100 _ q103)
   have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q20 19 rfl rfl) q99 q11 _ q104 (@Tropic.checked q5 q24 _ 19 rfl rfl)
   have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q64)
   have q107 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 1000000000000 rfl
   have q108 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q6 q7) (@Iff.refl _) (Q_gap q107)
   have q109 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 11 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q5 q63)
   have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q76) _ (Tropic.Mag.plus _ _ _ _ q106 _ q109)
   have q111 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))))) 19 rfl rfl
   have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 11 q6 19 rfl rfl) q108 q11 _ q110 q111
   have q118 := @Iff.mp _ (Tropic.Good q5 false false q22) (Tropic.Op.eqSub q5 q13 q18) (EjN_cast 6)
   have q119 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q24 17 q22 19 rfl rfl) q118
   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q76) _ (@Tropic.Mag.plus q5 q24 q45 _ (@Tropic.Mag.marked q5 q24 q45 q20 _ (@Tropic.spot_intro q5 q24 10 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 q45 _ q20
     (Tropic.Mag.rootMark q5 q45))) _ (@Tropic.Mag.weak q5 q24 q45 q43 q20 _ (Tropic.spot_intro q5 q24 9 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q102)
     (Tropic.Mag.twoMark q5 q45)))
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q20 19 rfl rfl) q99 q11 _ q129 (@Tropic.checked q5 q24 _ 19 rfl rfl)
   have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q76) _ (@Tropic.Mag.plus q5 q24 q45 _ (@Tropic.Mag.marked q5 q24 q45 q6 _ (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 q45 q6 q18
     (Tropic.Mag.leftMark _ _ _ _ q48))) _ (@Tropic.Mag.weak q5 q24 q45 q43 q6 _ (Tropic.spot_intro q5 q24 11 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q108)
     (Tropic.Mag.twoMark q5 q45)))
   have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 11 q6 19 rfl rfl) q108 q11 _ q131 q111
   have q145 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))))) 19 rfl rfl
   have q149 := fun (q1 : ¬q2 ≤ q3) => have q30 := (fun (q28 : ¬Tropic.Good q5 true false q21) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3) (@Tropic.Step.sign_cover q5 q21 q28)) :); have q31 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _
     (Tropic.spot_intro q5 q24 13 q21 19 rfl rfl) (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q27) (Tropic.Pack.spot (Nat.pow 19 13)) q31 :); have q38 := (fun
     (q12 : ¬Tropic.Promo q5 true q3 q17) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) q12 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q33
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q34 q35) :); (Tropic.Lin.finish q5 q24 true q3 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q3 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q3) (@And.left _ _ (@Cloud_growth _))) :) :);
     have q39 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) (@Eq.refl (Hy ℝ) q17) (Tropic.Step.cmp_link _ q43 _ _ q39 q42) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
     (@Tropic.spot_intro q5 _ 0 q7 19 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q45 _ q44) :); have q59 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) q39 q42
     (Tropic.Mag.twoMark q5 q45) :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ q44) _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q68 := (Tropic.Mag.weak _ _ _ q43 _ _
     (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) q39 q42 (Tropic.Mag.twoMark q5 q63) :); have q71 := (fun (q69 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ q43 _ _ q39 q42
     (Tropic.Step.prod_left q5 q14 q16 q17 rfl q69) :); have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.ofUnit q5 q24 q6 _ q44) :); have q79 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 4 q17 19 rfl rfl) q39 q42 (Tropic.Mag.twoMark q5 q6) :); have q83 := (fun (q81 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ q43 _ _ q39 q42 (Tropic.Step.prod_right q5 q14 q16 q17 rfl q81) :);
     have q114 := (fun (q62 : Tropic.Cmp q5 q43 q14 q7) => have q72 := (Tropic.Mag.weak q5 q24 q63 q43 q14 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q62 q71 (Tropic.Mag.twoMark q5 q63) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q62 q71
     (Tropic.Mag.twoMark q5 q6) :); have q87 := (fun (q75 : Tropic.Cmp q5 q43 q16 q7) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q75 q83
     (Tropic.Mag.twoMark q5 q6) :); have q85 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q80 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q78 _ q85) (@Tropic.checked q5 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q74) (Tropic.Pack.spot (Nat.pow 19 0)) q88 :); have q95 := (fun (q73 : ¬Tropic.Cmp q5 q43 q16 q19) =>
     have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) q73 :); have q93 := (Tropic.Lin.plus q5 q24 false q16 (Tropic.Pack.spot (Nat.pow 19 8)) q90 (Tropic.Pack.spot (Nat.pow 19 19)) q92 :);
     (Tropic.Lin.finish q5 q24 false q16 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 19))))
     (Tropic.Lin.plus _ _ _ _ _ q89 _ q93) 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) q83 :) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl)
     (Classical.byContradiction q95) q83 (Tropic.Mag.twoMark q5 q63) :); have q97 := (Tropic.Mag.plus _ _ _ _ q68 _ (Tropic.Mag.plus _ _ _ _ q72 _ q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q67 _ q97) (@Tropic.checked q5 q24 _ 19 rfl rfl) :); have q113 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q98 q105) q112 :); (Tropic.Mag.finish _ _ q113 :) :); have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q14 _ q61) (Tropic.Pack.spot (Nat.pow 19 0)) q115 :); have q122 := (fun (q60 : ¬Tropic.Cmp q5 q43 q14 q18) => have q117 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q24 6 q18 19 rfl rfl) q60 :); have q120 := (Tropic.Lin.plus q5 q24 false q14 (Tropic.Pack.spot (Nat.pow 19 6)) q117 (Tropic.Pack.spot (Nat.pow 19 17)) q119 :); (Tropic.Lin.finish q5 q24 false q14 false
     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16))
     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 17)))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q120) 0
     (@Tropic.checked q5 q24 _ 19 rfl rfl) q71 :) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 6 q18 19 rfl rfl) (Classical.byContradiction q122) q71
     (Tropic.Mag.twoMark q5 q45) :); have q134 := (fun (q125 : Tropic.Cmp q5 q43 q16 q7) => have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q24 q45 _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ q53) _ (@Tropic.Mag.plus q5 q24 q45 _ q59 _
     (@Tropic.Mag.plus q5 q24 q45 _ q123 _ (@Tropic.Mag.weak q5 q24 q45 q43 q16 _ (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q125 q83 (Tropic.Mag.twoMark q5 q45)))) :);
     have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) q8 q11 _ q126 (@Tropic.checked q5 q24 _ 19 rfl rfl) :);
     have q128 := (Tropic.Mag.joinOut _ _ _ _ q127 (@Tropic.Mag.forceOut q5 q24 q45 q18 q7 _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q19 _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) q57 q11 _ (@Tropic.Mag.plus q5 q24 q45 _
     (@Tropic.Mag.ofUnit q5 q24 q45 _ q76) _ (Tropic.Mag.plus _ _ _ _ q55 _ q58)) (@Tropic.checked q5 q24 _ 19 rfl rfl)) :); have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q130) q132 :);
     (Tropic.Mag.finish _ _ q133 :) :); have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q16 _ q74)
     (Tropic.Pack.spot (Nat.pow 19 0)) q135 :); have q140 := (fun (q124 : ¬Tropic.Cmp q5 q43 q16 q19) => have q137 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) q124 :);
     have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q137 (Tropic.Pack.spot (Nat.pow 19 19)) q92 :); (Tropic.Lin.finish q5 q24 false q16 false (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))))
     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Lin.plus _ _ _ _ _ q136 _ q138) 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) q83 :) :);
     have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 3 q16 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) (Classical.byContradiction q140) q83 (Tropic.Mag.twoMark q5 q45) :);
     have q142 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q123 _ q141) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q58) _ q142 :); have q144 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q46 _ q53) _ q143 :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q3 19 rfl rfl) q8 q11 _ q144 q145 :);
     have q147 := (Tropic.Mag.joinOut _ _ _ _ q146 (@Tropic.Mag.forceOut q5 q24 q45 q18 q7 _ (Tropic.spot_intro q5 q24 0 q7 19 rfl rfl) q19 _ (Tropic.spot_intro q5 q24 8 q19 19 rfl rfl) q57 q11 _ (@Tropic.Mag.plus q5 q24 q45 _
     (Tropic.Mag.ofUnit _ _ q45 _ q76) _ (Tropic.Mag.plus _ _ _ _ q55 _ q58)) (@Tropic.checked q5 q24 _ 19 rfl rfl)) :); have q148 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q130) q132 :); (Tropic.Mag.finish _ _ q148 :)
   exact Classical.byContradiction q149)

set_option maxHeartbeats 4000000 in
def roll (m j : ℕˢ) : HFin (m+1) := (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ((delta% (delta% ρ.1).2) + 1)) (fun ρ => ⟨min (delta% ρ.2) (delta% (delta% ρ.1).2), ((fun hpb0 => (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         exact Nat.lt_succ_of_le (Nat.min_le_right hpb0.snd hpb0.fst.snd)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ), min (delta% ρ.2) (delta% (delta% ρ.1).2) < Nat.succ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) j) (HFin (m + 1)) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) =>
                                           have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 q6 q3 :);
                                           have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat m 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + 1) _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q9 :);
                                           have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                           ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                           (fixed ℕ) Transfer.Prog.empty m) j) (HFin (m + 1)) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                         exact Transfer.doneClose _ _ q17)))

theorem hval_roll {m j} (h : j ≤ m) : hval (roll m j) = j := by (suffices q0 : ∀ {j m : ℕ}, j ≤ m → Fin.val (n := m + OfNat.ofNat (nat_lit 1)) (⟨min j m, roll._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                   (ρ : PUnit.{1}) => ℕ) PUnit.unit m) j)⟩ : Fin (m + OfNat.ofNat (nat_lit 1))) = j from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    let q11 := m + 1
                                                                    have q30 := fun (q16 : ShelfModel.Stage) => have q28 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 j q17) => have q26 := (fun (q19 : ShelfModel.Sample → ℕ)
                                                                      (q20 : Rep q16 m q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q19 (@Transfer.Prog.models_empty q16) q20 :);
                                                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i =>
                                                                      q19 i + 1) (@Transfer.Prog.models_empty q16) (@Transfer.Prog.rep_read q16 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _
                                                                      (@Transfer.Prog.models_push q16 _ _ _ _ _ _ _ q21 (@Transfer.tr_std q16 ℕ _))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :);
                                                                      have q25 := (@Transfer.Prog.fits q16 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, roll._proof_1 ρ⟩) (Transfer.Prog.push
                                                                      ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) j) (HFin q11) (fun i =>
                                                                      ⟨⟨PUnit.unit, q19 i⟩, q17 i⟩) q22 q24 :); (Transfer.doneBase q16 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q26 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q28 :)
                                                                    have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                      (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _
                                                                      (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q38 := (fun (q9 : Reidx q1)
                                                                      (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run i))
                                                                      (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12
                                                                      (@Transfer.tr_std q9.stage ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m 1) _ q13 :);
                                                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q4 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q14 :);
                                                                      have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q11)
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (roll m j) (fun i => ⟨PUnit.unit, q4 (q9.run i) + 1⟩) (fun i => ⟨min (q2 (q9.run i)) (q4
                                                                      (q9.run i)), roll._proof_1 ⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩⟩) q15 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11
                                                                      (roll m j)) _ q33 :); have q35 := (Transfer.tr_eq _ _ (hval (roll m j)) _ _ _ q34 (Rep.reidx q3 q9) :); have q37 := (Transfer.finish _ _ q35 (fun
                                                                      (q36 : ShelfModel.Sample) => q0 (q10 q36)) :); (Transfer.doneBase q9.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q38 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
                                                                    exact Transfer.doneClose _ _ q43); clear m j h; intro j m h); simp [h]

variable (z)

/-- Clipped at the upper boundary, for total legality. -/
def atSix (j : ℕˢ) :=
  z.G.res' (min (j : ℝˢ) (EjN 6 : ℝˢ)) (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _ _
                                            let q2 : (Hy ℝ) := hnatCast j
                                            let q3 : (Hy ℝ) := hnatCast (EjN 6)
                                            let q4 := min q2 q3
                                            have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                            let q8 := Ej 6
                                            let q9 := Tropic.Step.one q7
                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Ej 50) q9) (@Iff.refl _) q5
                                            have q11 := Tropic.Step.cmp_link q7 (Scale.v z.G) (Ej 50) q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                            let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => Tropic.Step.cost q7 q8)) (Tropic.fork q7 3 (fun h =>
                                              Ej 50) (Tropic.fork q7 4 (fun h => q4) fun h => q2)) }
                                            have q13 := Tropic.spot_intro q7 q12 2 (Tropic.Step.cost q7 q8) 11 rfl rfl
                                            let q14 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Ej 0) q8) (Scale.v z.G)
                                            have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q14)
                                            have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                            have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                            have q18 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q8 q9) (@Iff.refl _) q17
                                            let q19 := Tropic.Step.two q7
                                            have q20 := Tropic.Mag.weak q7 q12 q14 q19 q8 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) (Tropic.Step.cost q7 q8) (Tropic.Pack.spot (Nat.pow 11 2)) q13
                                              (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q7 q14)
                                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q16 _ q20)
                                            have q22 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 1))))))) 11 rfl rfl
                                            have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) q18 q11 _ q21 q22
                                            have q24 := Tropic.Mag.joinOut _ _ _ _ q23 (@Tropic.Mag.forceOut q7 q12 q14 q8 q9 _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q10 q11 _
                                              (@Tropic.Mag.weak q7 q12 q14 _ _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                              (@Tropic.Mag.rightMark q7 q14 _ _ (Tropic.Mag.rootMark q7 q14))) (@Tropic.checked q7 q12 _ 11 rfl rfl))
                                            have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl)
                                            have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q25) _ q16
                                            let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            let q31 := Tropic.Op.sub q7 q2 q4
                                            let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q35
                                            have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q36
                                            have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q34 q37
                                            have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q38
                                            have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q43 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q35)
                                              (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                                              (Tropic.X.NF.setup q7)) q41 q34 q42
                                            let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q36
                                            have q52 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q48) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48)
                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q36 q50 q51
                                            have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q8) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q8) q52
                                            have q54 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q3 q8)) (Tropic.Op.eqSub q7 q3 q8) (EjN_cast 6)
                                            have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q56 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q55 q51
                                            have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33)
                                            have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q59
                                            have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q28)
                                            have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q34 q66
                                            have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q4) q67
                                            have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q69 q34 q42
                                            have q72 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q69 q59
                                            have q82 := Tropic.X.D.good _ true q2 false _ _ q39 (Tropic.Op.minY q7 q2 q3)
                                            have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q28) q36
                                            have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q85 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33)
                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q36 q84 q37
                                            have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q85 q83
                                            have q88 := Tropic.X.D.good _ _ q2 _ _ _ q53 (Tropic.Step.of_zero _ _ true q54)
                                            have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q50 q41 q42
                                            have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q35)
                                            have q91 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q50 q90
                                            have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q28)
                                            have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q93
                                            have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q105 := fun (q1 : ¬Scale.Mod z.G q4) => have q47 := (fun (q44 : Tropic.Cmp q7 q19 q4 q8) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _
                                              (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q1 q11 _ (@Tropic.Mag.plus q7 q12 q14 _ q26 _ (@Tropic.Mag.plus q7 q12 q14 _ q20 _ (@Tropic.Mag.weak q7 q12 q14 q19 q4 _
                                              (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q8 _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) q44 (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) (Tropic.Mag.twoMark q7 q14))))
                                              (@Tropic.checked q7 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q45) :) :); have q49 := (Tropic.X.D.small q7 false q4 false q8 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48) (Tropic.X.NF.atom q7 q8) q47 :); have q57 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.good _ _ q4 _ _ _ q53 q54) q56 :); have q63 := (fun
                                              (q32 : ¬Tropic.Good q7 false false q31) => have q40 := (Tropic.X.D.good _ false q4 true _ _ q39 (Tropic.Op.minComp q7 q2 q3 q32) :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q40 q43) q57 q60 :); have q62 := (Tropic.X.D.donePos _ _ _ _ q61 (Tropic.X.NF.atom q7 q4) :); (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1 q62 :) :);
                                              have q65 := (fun (q30 : Tropic.Cmp q7 q19 q4 q31) => Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) (Classical.byContradiction q63) :);
                                              have q71 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q68 q65) q70 :); have q74 := (fun (q27 : ¬Tropic.Cmp q7 q19 q4 q2) =>
                                              have q29 := (Tropic.X.D.small q7 false q4 false q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q28) (Tropic.X.NF.atom q7 q2) q27 :); have q73 := (Tropic.X.D.donePos _ _ _ _
                                              (Tropic.X.D.plus _ _ _ _ _ _ q29 q71 q72) (Tropic.X.NF.atom q7 q4) :); (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1 q73 :) :); have q75 := (Tropic.Mag.weak q7 q12 q14 q19 q4 (Tropic.Pack.spot
                                              (Nat.pow 11 4)) (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q7 q12 5 q2 11 rfl rfl) (Classical.byContradiction q74) (Tropic.Step.cmp_z q7
                                              (Scale.v z.G) q4 q9 q1) (Tropic.Mag.twoMark q7 q14) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) :);
                                              have q80 := (fun (q77 : Tropic.Cmp q7 q19 q2 q31) => Tropic.Step.cmp_link _ _ _ _ q77 q78 (Classical.byContradiction q63) :); have q81 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.small _ true _ true _ _ q68 q80) q70 :); have q100 := (fun (q76 : ¬Tropic.Cmp q7 q19 q2 q8) => have q87 := (Tropic.X.D.small q7 true q2 true q8 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48) (Tropic.X.NF.atom q7 q8) q76 :); have q92 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q87 q55)
                                              (Tropic.X.D.negate _ _ _ _ _ q88 q89) q91 :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q81 q82 q86) q92 q94 :); have q97 := (Tropic.X.D.doneNeg _ _ _ _ _ q95
                                              (Tropic.X.NF.atom q7 q2) q96 :); have q98 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast j) q97 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) (Tropic.Step.cmp_z q7
                                              (Scale.v z.G) q4 q9 q1) q98 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl)
                                              (Classical.byContradiction q100) q78 (Tropic.Mag.twoMark q7 q14) :); have q102 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q75 _ q101) :);
                                              have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q26 _ q102)
                                              (@Tropic.checked q7 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q103) :)
                                            exact Classical.byContradiction q105))

def atNine (k : ℕˢ) :=
  z.G.res' (min (k : ℝˢ) (EjN 9 : ℝˢ)) (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _ _
                                            let q2 : (Hy ℝ) := hnatCast k
                                            let q3 : (Hy ℝ) := hnatCast (EjN 9)
                                            let q4 := min q2 q3
                                            have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                            let q8 := Ej 9
                                            let q9 := Tropic.Step.one q7
                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Ej 50) q9) (@Iff.refl _) q5
                                            have q11 := Tropic.Step.cmp_link q7 (Scale.v z.G) (Ej 50) q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                            let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => Tropic.Step.cost q7 q8)) (Tropic.fork q7 3 (fun h =>
                                              Ej 50) (Tropic.fork q7 4 (fun h => q4) fun h => q2)) }
                                            have q13 := Tropic.spot_intro q7 q12 2 (Tropic.Step.cost q7 q8) 11 rfl rfl
                                            let q14 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Ej 0) q8) (Scale.v z.G)
                                            have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q14)
                                            have q16 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q15)
                                            have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
                                            have q18 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q8 q9) (@Iff.refl _) q17
                                            let q19 := Tropic.Step.two q7
                                            have q20 := Tropic.Mag.weak q7 q12 q14 q19 q8 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) (Tropic.Step.cost q7 q8) (Tropic.Pack.spot (Nat.pow 11 2)) q13
                                              (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q7 q14)
                                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q16 _ q20)
                                            have q22 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 1))))))) 11 rfl rfl
                                            have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) q18 q11 _ q21 q22
                                            have q24 := Tropic.Mag.joinOut _ _ _ _ q23 (@Tropic.Mag.forceOut q7 q12 q14 q8 q9 _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q10 q11 _
                                              (@Tropic.Mag.weak q7 q12 q14 _ _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                              (@Tropic.Mag.rightMark q7 q14 _ _ (Tropic.Mag.rootMark q7 q14))) (@Tropic.checked q7 q12 _ 11 rfl rfl))
                                            have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl)
                                            have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q25) _ q16
                                            let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            let q31 := Tropic.Op.sub q7 q2 q4
                                            let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q35
                                            have q37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q36
                                            have q38 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q34 q37
                                            have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q38
                                            have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q43 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q35)
                                              (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                                              (Tropic.X.NF.setup q7)) q41 q34 q42
                                            let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                            have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q36
                                            have q52 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q48) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48)
                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q36 q50 q51
                                            have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q8) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q8) q52
                                            have q54 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q3 q8)) (Tropic.Op.eqSub q7 q3 q8) (EjN_cast 9)
                                            have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q56 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q55 q51
                                            have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33)
                                            have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q58 q59
                                            have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q28)
                                            have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q34 q66
                                            have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q4) q67
                                            have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q69 q34 q42
                                            have q72 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q69 q59
                                            have q82 := Tropic.X.D.good _ true q2 false _ _ q39 (Tropic.Op.minY q7 q2 q3)
                                            have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q28) q36
                                            have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q85 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q33)
                                              (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q36 q84 q37
                                            have q86 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q85 q83
                                            have q88 := Tropic.X.D.good _ _ q2 _ _ _ q53 (Tropic.Step.of_zero _ _ true q54)
                                            have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q50 q41 q42
                                            have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q35)
                                            have q91 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q50 q90
                                            have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q28)
                                            have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q93
                                            have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q105 := fun (q1 : ¬Scale.Mod z.G q4) => have q47 := (fun (q44 : Tropic.Cmp q7 q19 q4 q8) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _
                                              (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q1 q11 _ (@Tropic.Mag.plus q7 q12 q14 _ q26 _ (@Tropic.Mag.plus q7 q12 q14 _ q20 _ (@Tropic.Mag.weak q7 q12 q14 q19 q4 _
                                              (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q8 _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl) q44 (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) (Tropic.Mag.twoMark q7 q14))))
                                              (@Tropic.checked q7 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q45) :) :); have q49 := (Tropic.X.D.small q7 false q4 false q8 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48) (Tropic.X.NF.atom q7 q8) q47 :); have q57 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.good _ _ q4 _ _ _ q53 q54) q56 :); have q63 := (fun
                                              (q32 : ¬Tropic.Good q7 false false q31) => have q40 := (Tropic.X.D.good _ false q4 true _ _ q39 (Tropic.Op.minComp q7 q2 q3 q32) :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q40 q43) q57 q60 :); have q62 := (Tropic.X.D.donePos _ _ _ _ q61 (Tropic.X.NF.atom q7 q4) :); (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1 q62 :) :);
                                              have q65 := (fun (q30 : Tropic.Cmp q7 q19 q4 q31) => Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) (Classical.byContradiction q63) :);
                                              have q71 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q68 q65) q70 :); have q74 := (fun (q27 : ¬Tropic.Cmp q7 q19 q4 q2) =>
                                              have q29 := (Tropic.X.D.small q7 false q4 false q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q28) (Tropic.X.NF.atom q7 q2) q27 :); have q73 := (Tropic.X.D.donePos _ _ _ _
                                              (Tropic.X.D.plus _ _ _ _ _ _ q29 q71 q72) (Tropic.X.NF.atom q7 q4) :); (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1 q73 :) :); have q75 := (Tropic.Mag.weak q7 q12 q14 q19 q4 (Tropic.Pack.spot
                                              (Nat.pow 11 4)) (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q7 q12 5 q2 11 rfl rfl) (Classical.byContradiction q74) (Tropic.Step.cmp_z q7
                                              (Scale.v z.G) q4 q9 q1) (Tropic.Mag.twoMark q7 q14) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) (Tropic.Step.cmp_z q7 (Scale.v z.G) q4 q9 q1) :);
                                              have q80 := (fun (q77 : Tropic.Cmp q7 q19 q2 q31) => Tropic.Step.cmp_link _ _ _ _ q77 q78 (Classical.byContradiction q63) :); have q81 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.small _ true _ true _ _ q68 q80) q70 :); have q100 := (fun (q76 : ¬Tropic.Cmp q7 q19 q2 q8) => have q87 := (Tropic.X.D.small q7 true q2 true q8 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q48) (Tropic.X.NF.atom q7 q8) q76 :); have q92 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q87 q55)
                                              (Tropic.X.D.negate _ _ _ _ _ q88 q89) q91 :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q81 q82 q86) q92 q94 :); have q97 := (Tropic.X.D.doneNeg _ _ _ _ _ q95
                                              (Tropic.X.NF.atom q7 q2) q96 :); have q98 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast k) q97 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) (Tropic.Step.cmp_z q7
                                              (Scale.v z.G) q4 q9 q1) q98 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q8 11 rfl rfl)
                                              (Classical.byContradiction q100) q78 (Tropic.Mag.twoMark q7 q14) :); have q102 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q75 _ q101) :);
                                              have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q4 11 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q26 _ q102)
                                              (@Tropic.checked q7 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q103) :)
                                            exact Classical.byContradiction q105))

/-- Tilt mesh (coarse index, fine index). -/
def tick (j k : ℕˢ) := (atSix z j + atNine z k / (2*tier z 9)) / (10*tier z 6)

theorem legal_tick : Legal (tick z) := by unfold tick atSix atNine; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     let q6 := internalSpace Dyn
                                                                     let q11 := 10 * tier z 6
                                                                     let q13 : (Hy ℝ) := hnatCast (EjN 6)
                                                                     have q29 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                                                                     have q30 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q31 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q30 }
                                                                     let q32 := Ej 6
                                                                     let q33 := Ej 50
                                                                     let q34 := Tropic.Step.one q31
                                                                     have q35 := @Iff.mp _ (¬Tropic.Cmp q31 q32 q33 q34) (@Iff.refl _) q29
                                                                     let q36 := Scale.v z.G
                                                                     have q37 := Tropic.Step.cmp_link q31 q36 q33 q34 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                     let q38 := fun (h : ℕ) => q34
                                                                     let q39 := Tropic.Step.cost q31 q32
                                                                     let q40 := Tropic.fork q31 0 q38 (Tropic.fork q31 1 (fun h => q32) fun h => q39)
                                                                     let q41 := fun (h : ℕ) => q33
                                                                     let q43 := Tropic.Mag.join q31 (Tropic.Mag.join q31 (Ej 0) q32) q36
                                                                     have q44 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q31 q43)
                                                                     have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                                                     have q47 := @Iff.mp _ (¬Tropic.Cmp q31 (Ej 0) q32 q34) (@Iff.refl _) q46
                                                                     let q48 := Tropic.Step.two q31
                                                                     let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31))
                                                                     let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q62
                                                                     have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) q63
                                                                     have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31))
                                                                     let q75 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31))
                                                                     let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q75
                                                                     have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) q63
                                                                     have q80 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q75) q63 q76 (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q63 q78 q79
                                                                     have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q13 q32) (Tropic.X.NF.atom q31 q13) (Tropic.X.NF.atom q31 q32) q80
                                                                     have q82 := @Iff.mp _ (Tropic.Good q31 false false (Tropic.Op.sub q31 q13 q32)) (Tropic.Op.eqSub q31 q13 q32) (EjN_cast 6)
                                                                     have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q83 q79
                                                                     have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q78 q68 q69
                                                                     have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q62)
                                                                     have q124 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q78 q123
                                                                     let q141 := 2 * tier z 9
                                                                     let q143 : (Hy ℝ) := hnatCast (EjN 9)
                                                                     have q156 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                                                                     let q157 := Ej 9
                                                                     have q158 := @Iff.mp _ (¬Tropic.Cmp q31 q157 q33 q34) (@Iff.refl _) q156
                                                                     have q159 := Tropic.Step.cmp_link q31 q36 q33 q34 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q158)
                                                                     let q160 := Tropic.Step.cost q31 q157
                                                                     let q161 := Tropic.fork q31 0 q38 (Tropic.fork q31 1 (fun h => q157) fun h => q160)
                                                                     let q163 := Tropic.Mag.join q31 (Tropic.Mag.join q31 (Ej 0) q157) q36
                                                                     have q164 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q31 q163)
                                                                     have q166 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
                                                                     have q167 := @Iff.mp _ (¬Tropic.Cmp q31 (Ej 0) q157 q34) (@Iff.refl _) q166
                                                                     let q181 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31))
                                                                     let q182 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q181
                                                                     have q183 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) q182
                                                                     have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q181 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     let q193 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q157 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31))
                                                                     let q194 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q193
                                                                     have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) q182
                                                                     have q198 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q193) q182 q194 (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q182 q196 q197
                                                                     have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q143 q157) (Tropic.X.NF.atom q31 q143) (Tropic.X.NF.atom q31 q157) q198
                                                                     have q200 := @Iff.mp _ (Tropic.Good q31 false false (Tropic.Op.sub q31 q143 q157)) (Tropic.Op.eqSub q31 q143 q157) (EjN_cast 9)
                                                                     have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q202 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q201 q197
                                                                     have q204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q196 q187 q69
                                                                     have q239 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q181)
                                                                     have q240 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q196 q239
                                                                     have q334 : (∀ (q261 : NSA.Obj.El (fixed ℕ)), Scale.Mod z.G (min (hnatCast q261) q13)) := fun (q261 : NSA.Obj.El (fixed ℕ)) => let q263 : (Hy ℝ) := hnatCast q261;
                                                                       let q264 := (min q263 q13 :); let q265 : (Tropic.Basis q31) := { base := 11, env := Tropic.fork q31 2 q40 (Tropic.fork q31 3 q41 (Tropic.fork q31 4 (fun h => q264)
                                                                       fun h => q263)) }; have q266 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q31 q265 0 q34 11 rfl rfl) :); have q267 := (Tropic.Mag.marked q31 q265 q43 q32
                                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q31 q265 2 q39 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q44) :); have q268 := (Tropic.Mag.weak _ _ _ q48 _ _
                                                                       (Tropic.spot_intro q31 q265 1 q32 11 rfl rfl) _ _ (Tropic.spot_intro q31 q265 2 q39 11 rfl rfl) (Tropic.Step.cost_lb q31 q32) (Tropic.Step.cmp_z _ _ _ _ q47)
                                                                       (Tropic.Mag.twoMark q31 q43) :); have q269 := (Tropic.Mag.plus q31 q265 q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q267 (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) q268 :); have q270 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q266) _ q269 :);
                                                                       have q271 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q31 _ 0 q34 11 rfl rfl) _ _ (@Tropic.spot_intro q31 _ 1 q32 11 rfl rfl) q47 q37 _ q270
                                                                       (@Tropic.checked q31 q265 _ 11 rfl rfl) :); have q272 := (Tropic.Mag.joinOut _ _ _ _ q271 (@Tropic.Mag.forceOut q31 q265 q43 q32 q34 _
                                                                       (Tropic.spot_intro q31 q265 0 q34 11 rfl rfl) q33 _ (@Tropic.spot_intro q31 q265 3 q33 11 rfl rfl) q35 q37 _ (@Tropic.Mag.weak q31 q265 q43 q36 q33 _
                                                                       (@Tropic.spot_intro q31 q265 3 q33 11 rfl rfl) q34 _ (Tropic.spot_intro q31 q265 0 q34 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                       (@Tropic.Mag.rightMark q31 q43 _ q36 (Tropic.Mag.rootMark q31 q43))) (@Tropic.checked q31 q265 _ 11 rfl rfl)) :); have q273 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.ofUnit _ _ q43 _ q266) _ q267 :); let q275 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q263 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) :); let q278 := (Tropic.Op.sub q31 q263 q264 :); let q280 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q264 (nat_lit 1) (@Cash.Proof.eps
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31)) :); have q281 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q280 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q282 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q281 q64 :); have q283 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q13 q264) (Tropic.X.NF.atom q31 q13)
                                                                       (Tropic.X.NF.atom q31 q264) q282 :); have q285 := (@Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q68 q281 q69 :); have q292 := (@Cash.Proof.azl (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q280) :); have q293 := (@Cash.Proof.left0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q86 q292 :); have q299 := (@Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31)
                                                                       (⟨1, 0, 0⟩) q275) :); have q300 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q281 q299 :); have q301 := (Tropic.X.NF.sub _ _ _ _ _ _ _
                                                                       (Tropic.Op.subRow q31 q263 q264) (Tropic.X.NF.atom q31 q263) (Tropic.X.NF.atom q31 q264) q300 :); have q302 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q275
                                                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q303 := (@Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q302 q281 q69 :); have q305 := (@Cash.Proof.right0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q302 q292 :); have q315 := (Tropic.X.D.good _ true q263 false _ _ q283 (Tropic.Op.minY q31 q263 q13) :); have q316 := (@Cash.Proof.aj
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q275) q63 :); have q317 := (@Cash.Proof.cLeaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q318 := (@Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q31) q63 (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q280) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q280) (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q63 q317 q64 :); have q319 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q318 q316 :); have q321 := (@Cash.Proof.azr (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q275) :); have q322 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q68 q321 :); have q324 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q333 := (fun
                                                                       (q262 : ¬Scale.Mod z.G q264) => have q289 := (fun (q286 : Tropic.Cmp q31 q48 q264 q32) => have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q265 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q265 4 q264 11 rfl rfl) q262 q37 _ (@Tropic.Mag.plus q31 q265 q43 _ q273 _
                                                                       (@Tropic.Mag.plus q31 q265 q43 _ q268 _ (@Tropic.Mag.weak q31 q265 q43 q48 q264 _ (Tropic.spot_intro q31 q265 4 q264 11 rfl rfl) q32 _
                                                                       (Tropic.spot_intro q31 q265 1 q32 11 rfl rfl) q286 (Tropic.Step.cmp_z q31 q36 q264 q34 q262) (Tropic.Mag.twoMark q31 q43)))) (@Tropic.checked q31 q265 _ 11 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q272 q287) :) :); have q290 := (Tropic.X.D.small q31 false q264 false q32 q76 (Tropic.X.NF.atom q31 q32) q289 :);
                                                                       have q291 := (Tropic.X.D.plus _ _ _ _ _ _ q290 (@Tropic.X.D.good q31 _ q264 _ _ _ q81 q82) q84 :); have q296 := (fun (q279 : ¬Tropic.Good q31 false false q278) =>
                                                                       have q284 := (Tropic.X.D.good _ false q264 true _ _ q283 (Tropic.Op.minComp q31 q263 q13 q279) :); have q294 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.negate _ _ _ _ _ q284 q285) q291 q293 :); have q295 := (Tropic.X.D.donePos _ _ _ _ q294 (Tropic.X.NF.atom q31 q264) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q264 q34 q262 q295 :) :); have q298 := (fun (q277 : Tropic.Cmp q31 q48 q264 q278) => Tropic.Step.cmp_link _ _ _ _ q277
                                                                       (Tropic.Step.cmp_z q31 q36 q264 q34 q262) (Classical.byContradiction q296) :); have q304 := (Tropic.X.D.negate _ _ _ _ _
                                                                       (Tropic.X.D.small _ false _ true _ _ q301 q298) q303 :); have q307 := (fun (q274 : ¬Tropic.Cmp q31 q48 q264 q263) =>
                                                                       have q276 := (Tropic.X.D.small q31 false q264 false q263 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q275) (Tropic.X.NF.atom q31 q263) q274 :);
                                                                       have q306 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q276 q304 q305) (Tropic.X.NF.atom q31 q264) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q264 q34 q262 q306 :) :); have q308 := (Tropic.Mag.weak q31 q265 q43 q48 q264 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                       (Tropic.spot_intro q31 q265 4 q264 11 rfl rfl) q263 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q31 q265 5 q263 11 rfl rfl) (Classical.byContradiction q307)
                                                                       (Tropic.Step.cmp_z q31 q36 q264 q34 q262) (Tropic.Mag.twoMark q31 q43) :); have q311 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q307)
                                                                       (Tropic.Step.cmp_z q31 q36 q264 q34 q262) :); have q313 := (fun (q310 : Tropic.Cmp q31 q48 q263 q278) => Tropic.Step.cmp_link _ _ _ _ q310 q311
                                                                       (Classical.byContradiction q296) :); have q314 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q301 q313) q303 :); have q328 := (fun
                                                                       (q309 : ¬Tropic.Cmp q31 q48 q263 q32) => have q320 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q31 _ q263 q76 _ (@Tropic.X.D.small q31 _ q263 _ q32 q76
                                                                       (Tropic.X.NF.atom q31 q32) q309) q83) (@Tropic.X.D.negate q31 _ q263 _ _ (@Tropic.X.D.good q31 _ q263 _ _ _ q81 (Tropic.Step.of_zero _ _ true q82)) q122) q124 :);
                                                                       have q323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q314 q315 q319) q320 q322 :); have q325 := (Tropic.X.D.doneNeg _ _ _ _ _ q323
                                                                       (Tropic.X.NF.atom q31 q263) q324 :); have q326 := (Tropic.Step.sign_zero q31 q263 (trop_hnatCast q261) q325 :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q307) (Tropic.Step.cmp_z q31 q36 q264 q34 q262) q326 :) :); have q329 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q265 5 q263 11 rfl rfl) _ _ (Tropic.spot_intro q31 q265 1 q32 11 rfl rfl) (Classical.byContradiction q328) q311 (Tropic.Mag.twoMark q31 q43) :);
                                                                       have q330 := (Tropic.Mag.plus _ _ _ _ q268 _ (Tropic.Mag.plus _ _ _ _ q308 _ q329) :); have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q265 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q265 4 q264 11 rfl rfl) q262 q37 _ (Tropic.Mag.plus _ _ _ _ q273 _ q330)
                                                                       (@Tropic.checked q31 q265 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q272 q331) :) :); (Classical.byContradiction q333 :)
                                                                     have q408 : (∀ (q335 : NSA.Obj.El (fixed ℕ)), Scale.Mod z.G (min (hnatCast q335) q143)) := fun (q335 : NSA.Obj.El (fixed ℕ)) => let q337 : (Hy ℝ) := hnatCast q335;
                                                                       let q338 := (min q337 q143 :); let q339 : (Tropic.Basis q31) := { base := 11, env := Tropic.fork q31 2 q161 (Tropic.fork q31 3 q41 (Tropic.fork q31 4 (fun h => q338)
                                                                       fun h => q337)) }; have q340 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q31 q339 0 q34 11 rfl rfl) :); have q341 := (Tropic.Mag.marked q31 q339 q163 q157
                                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q31 q339 2 q160 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q164) :); have q342 := (Tropic.Mag.weak _ _ _ q48 _ _
                                                                       (Tropic.spot_intro q31 q339 1 q157 11 rfl rfl) _ _ (Tropic.spot_intro q31 q339 2 q160 11 rfl rfl) (Tropic.Step.cost_lb q31 q157) (Tropic.Step.cmp_z _ _ _ _ q167)
                                                                       (Tropic.Mag.twoMark q31 q163) :); have q343 := (Tropic.Mag.plus q31 q339 q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q341 (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) q342 :); have q344 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.ofUnit _ _ q163 _ q340) _ q343 :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q31 _ 0 q34 11 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q31 _ 1 q157 11 rfl rfl) q167 q159 _ q344 (@Tropic.checked q31 q339 _ 11 rfl rfl) :); have q346 := (Tropic.Mag.joinOut _ _ _ _ q345
                                                                       (@Tropic.Mag.forceOut q31 q339 q163 q157 q34 _ (Tropic.spot_intro q31 q339 0 q34 11 rfl rfl) q33 _ (@Tropic.spot_intro q31 q339 3 q33 11 rfl rfl) q158 q159 _
                                                                       (@Tropic.Mag.weak q31 q339 q163 q36 q33 _ (@Tropic.spot_intro q31 q339 3 q33 11 rfl rfl) q34 _ (Tropic.spot_intro q31 q339 0 q34 11 rfl rfl) (@high_size _ qi1)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q158) (@Tropic.Mag.rightMark q31 q163 _ q36 (Tropic.Mag.rootMark q31 q163))) (@Tropic.checked q31 q339 _ 11 rfl rfl)) :);
                                                                       have q347 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q163 _ q340) _ q341 :); let q349 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q337 (nat_lit 1)
                                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31)) :); let q352 := (Tropic.Op.sub q31 q337 q338 :); let q354 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q338
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31)) :); have q355 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q354 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :);
                                                                       have q356 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q355 q183 :); have q357 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q143 q338)
                                                                       (Tropic.X.NF.atom q31 q143) (Tropic.X.NF.atom q31 q338) q356 :); have q359 := (@Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q187 q355 q69 :);
                                                                       have q366 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q354) :); have q367 := (@Cash.Proof.left0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q204 q366 :); have q373 := (@Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31)
                                                                       (⟨1, 0, 0⟩) q349) :); have q374 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q355 q373 :); have q375 := (Tropic.X.NF.sub _ _ _ _ _ _ _
                                                                       (Tropic.Op.subRow q31 q337 q338) (Tropic.X.NF.atom q31 q337) (Tropic.X.NF.atom q31 q338) q374 :); have q376 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q349
                                                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q377 := (@Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q376 q355 q69 :); have q379 := (@Cash.Proof.right0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q376 q366 :); have q389 := (Tropic.X.D.good _ true q337 false _ _ q357 (Tropic.Op.minY q31 q337 q143) :); have q390 := (@Cash.Proof.aj
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q349) q182 :); have q391 := (@Cash.Proof.cLeaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) q354 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q392 := (@Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q31) q182 (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q354) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q354) (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q182 q391 q183 :); have q393 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q392 q390 :); have q395 := (@Cash.Proof.azr (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q349) :); have q396 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q187 q395 :); have q398 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q407 := (fun
                                                                       (q336 : ¬Scale.Mod z.G q338) => have q363 := (fun (q360 : Tropic.Cmp q31 q48 q338 q157) => have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q339 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q339 4 q338 11 rfl rfl) q336 q159 _ (@Tropic.Mag.plus q31 q339 q163 _ q347 _
                                                                       (@Tropic.Mag.plus q31 q339 q163 _ q342 _ (@Tropic.Mag.weak q31 q339 q163 q48 q338 _ (Tropic.spot_intro q31 q339 4 q338 11 rfl rfl) q157 _
                                                                       (Tropic.spot_intro q31 q339 1 q157 11 rfl rfl) q360 (Tropic.Step.cmp_z q31 q36 q338 q34 q336) (Tropic.Mag.twoMark q31 q163))))
                                                                       (@Tropic.checked q31 q339 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q346 q361) :) :);
                                                                       have q364 := (Tropic.X.D.small q31 false q338 false q157 q194 (Tropic.X.NF.atom q31 q157) q363 :); have q365 := (Tropic.X.D.plus _ _ _ _ _ _ q364
                                                                       (@Tropic.X.D.good q31 _ q338 _ _ _ q199 q200) q202 :); have q370 := (fun (q353 : ¬Tropic.Good q31 false false q352) =>
                                                                       have q358 := (Tropic.X.D.good _ false q338 true _ _ q357 (Tropic.Op.minComp q31 q337 q143 q353) :); have q368 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.negate _ _ _ _ _ q358 q359) q365 q367 :); have q369 := (Tropic.X.D.donePos _ _ _ _ q368 (Tropic.X.NF.atom q31 q338) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q338 q34 q336 q369 :) :); have q372 := (fun (q351 : Tropic.Cmp q31 q48 q338 q352) => Tropic.Step.cmp_link _ _ _ _ q351
                                                                       (Tropic.Step.cmp_z q31 q36 q338 q34 q336) (Classical.byContradiction q370) :); have q378 := (Tropic.X.D.negate _ _ _ _ _
                                                                       (Tropic.X.D.small _ false _ true _ _ q375 q372) q377 :); have q381 := (fun (q348 : ¬Tropic.Cmp q31 q48 q338 q337) =>
                                                                       have q350 := (Tropic.X.D.small q31 false q338 false q337 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q349) (Tropic.X.NF.atom q31 q337) q348 :);
                                                                       have q380 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q350 q378 q379) (Tropic.X.NF.atom q31 q338) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q338 q34 q336 q380 :) :); have q382 := (Tropic.Mag.weak q31 q339 q163 q48 q338 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                       (Tropic.spot_intro q31 q339 4 q338 11 rfl rfl) q337 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q31 q339 5 q337 11 rfl rfl) (Classical.byContradiction q381)
                                                                       (Tropic.Step.cmp_z q31 q36 q338 q34 q336) (Tropic.Mag.twoMark q31 q163) :); have q385 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q381)
                                                                       (Tropic.Step.cmp_z q31 q36 q338 q34 q336) :); have q387 := (fun (q384 : Tropic.Cmp q31 q48 q337 q352) => Tropic.Step.cmp_link _ _ _ _ q384 q385
                                                                       (Classical.byContradiction q370) :); have q388 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q375 q387) q377 :); have q402 := (fun
                                                                       (q383 : ¬Tropic.Cmp q31 q48 q337 q157) => have q394 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q31 _ q337 q194 _ (@Tropic.X.D.small q31 _ q337 _ q157 q194
                                                                       (Tropic.X.NF.atom q31 q157) q383) q201) (@Tropic.X.D.negate q31 _ q337 _ _ (@Tropic.X.D.good q31 _ q337 _ _ _ q199 (Tropic.Step.of_zero _ _ true q200)) q238) q240 :);
                                                                       have q397 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q388 q389 q393) q394 q396 :); have q399 := (Tropic.X.D.doneNeg _ _ _ _ _ q397
                                                                       (Tropic.X.NF.atom q31 q337) q398 :); have q400 := (Tropic.Step.sign_zero q31 q337 (trop_hnatCast q335) q399 :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q381) (Tropic.Step.cmp_z q31 q36 q338 q34 q336) q400 :) :); have q403 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q339 5 q337 11 rfl rfl) _ _ (Tropic.spot_intro q31 q339 1 q157 11 rfl rfl) (Classical.byContradiction q402) q385 (Tropic.Mag.twoMark q31 q163) :);
                                                                       have q404 := (Tropic.Mag.plus _ _ _ _ q342 _ (Tropic.Mag.plus _ _ _ _ q382 _ q403) :); have q405 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q339 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q339 4 q338 11 rfl rfl) q336 q159 _ (Tropic.Mag.plus _ _ _ _ q347 _ q404)
                                                                       (@Tropic.checked q31 q339 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q346 q405) :) :); (Classical.byContradiction q407 :)
                                                                     exact fun (q1 : Probe) => have q410 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) =>
                                                                       have q260 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℕ)) (q10 : Plot q9) => have q15 := (fun
                                                                       (q12 : NSA.Obj.El q7.obj) => @instMinHy._proof_1 ℝ Real.instMin (hnatCast (q4 (ieval q8 q12))) q13 :); have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                       (Option Unit))) Transfer.Prog.empty q7 :); have q19 := (fun (q17 : NSA.Obj.El q7.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (q4 (ieval q8 q17)) :);
                                                                       have q20 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q16 (Plot.app
                                                                       (Plot.asLegal q5 q7) q20) :); have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hnatCast (q4 (ieval q8 i))) q16
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q21) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q13 q7 :);
                                                                       have q24 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q22 q23) :);
                                                                       have q139 : (∀ (q25 : NSA.Obj.El q7.obj), Scale.Mod z.G (min (hnatCast (q4 (ieval q8 q25))) q13)) := (fun (q25 : NSA.Obj.El q7.obj) => let q27 : (Hy ℝ) := hnatCast (q4
                                                                       (ieval q8 q25)); let q28 := (min q27 q13 :); let q42 : (Tropic.Basis q31) := { base := 11, env := Tropic.fork q31 2 q40 (Tropic.fork q31 3 q41 (Tropic.fork q31 4
                                                                       (fun h => q28) fun h => q27)) }; have q45 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q31 q42 2 q39 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q44) :);
                                                                       have q49 := (Tropic.Mag.weak q31 q42 q43 q48 q32 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q31 q42 1 q32 11 rfl rfl) q39 (Tropic.Pack.spot (Nat.pow 11 2))
                                                                       (Tropic.spot_intro q31 q42 2 q39 11 rfl rfl) (Tropic.Step.cost_lb q31 q32) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q31 q43) :);
                                                                       have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q31 _ _ _ (@Tropic.Mag.ofOne q31 _ _ (@Tropic.spot_intro q31 _ 0 q34 11 rfl rfl))) _
                                                                       (Tropic.Mag.plus _ _ _ _ q45 _ q49) :); have q51 := (Tropic.checked q31 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q42 1 q32 11 rfl rfl) q47 q37 _ q50 q51 :); have q53 := (Tropic.Mag.joinOut _ _ _ _ q52
                                                                       (@Tropic.Mag.forceOut q31 q42 q43 q32 q34 _ (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) q33 _ (@Tropic.spot_intro q31 q42 3 q33 11 rfl rfl) q35 q37 _
                                                                       (@Tropic.Mag.weak q31 q42 q43 q36 q33 _ (@Tropic.spot_intro q31 q42 3 q33 11 rfl rfl) q34 _ (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) (@high_size _ qi1)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q31 q43 _ q36 (Tropic.Mag.rootMark q31 q43))) (@Tropic.checked q31 q42 _ 11 rfl rfl)) :);
                                                                       have q54 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q54) _ q45 :);
                                                                       let q58 := (Tropic.Op.sub q31 q27 q28 :); let q60 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31)) :);
                                                                       have q61 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q65 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q61 q64 :); have q66 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q13 q28) (Tropic.X.NF.atom q31 q13)
                                                                       (Tropic.X.NF.atom q31 q28) q65 :); have q70 := (@Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q31) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q60)
                                                                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q62) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q60) (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) q68 q61 q69 :); have q87 := (@Cash.Proof.azl
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q60) :); have q88 := (@Cash.Proof.left0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q86 q87 :); let q94 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) :); let q95 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q94 :); have q96 := (@Cash.Proof.azr (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) q95 :); have q97 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q61 q96 :); have q98 := (Tropic.X.NF.sub _ _ _ _ _ _ _
                                                                       (Tropic.Op.subRow q31 q27 q28) (Tropic.X.NF.atom q31 q27) (Tropic.X.NF.atom q31 q28) q97 :); have q99 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q94
                                                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q100 := (@Cash.Proof.both _ (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q99 q61 q69 :); have q103 := (@Cash.Proof.right0 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q99 q87 :); have q113 := (Tropic.X.D.good _ true q27 false _ _ q66 (Tropic.Op.minY q31 q27 q13) :); have q114 := (@Cash.Proof.cLeaf
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q115 := (@Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q31) q63 (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q60) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q60) (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q63 q114 q64 :); let q116 := (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q94 :); have q117 := (@Cash.Proof.aj (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) q116 q63 :); have q118 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q115 q117 :); have q121 := (Tropic.X.D.good _ _ q27 _ _ _ q81
                                                                       (Tropic.Step.of_zero _ _ true q82) :); have q126 := (@Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) q116 :); have q127 := (@Cash.Proof.left1 (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) q116 q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q62) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) q116 q68 q126 :);
                                                                       have q129 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q138 := (fun (q26 : ¬Scale.Mod z.G q28) => have q74 := (fun
                                                                       (q71 : Tropic.Cmp q31 q48 q28 q32) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q31 q42 4 q28 11 rfl rfl) q26 q37 _ (@Tropic.Mag.plus q31 q42 q43 _ q55 _ (@Tropic.Mag.plus q31 q42 q43 _ q49 _
                                                                       (@Tropic.Mag.weak q31 q42 q43 q48 q28 _ (Tropic.spot_intro q31 q42 4 q28 11 rfl rfl) q32 _ (Tropic.spot_intro q31 q42 1 q32 11 rfl rfl) q71
                                                                       (Tropic.Step.cmp_z q31 q36 q28 q34 q26) (Tropic.Mag.twoMark q31 q43)))) (@Tropic.checked q31 q42 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q53 q72) :) :); have q77 := (Tropic.X.D.small q31 false q28 false q32 q76 (Tropic.X.NF.atom q31 q32) q74 :);
                                                                       have q85 := (Tropic.X.D.plus _ _ _ _ _ _ q77 (Tropic.X.D.good _ _ q28 _ _ _ q81 q82) q84 :); have q91 := (fun (q59 : ¬Tropic.Good q31 false false q58) =>
                                                                       have q67 := (Tropic.X.D.good _ false q28 true _ _ q66 (Tropic.Op.minComp q31 q27 q13 q59) :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.negate _ _ _ _ _ q67 q70) q85 q88 :); have q90 := (Tropic.X.D.donePos _ _ _ _ q89 (Tropic.X.NF.atom q31 q28) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q28 q34 q26 q90 :) :); have q93 := (fun (q57 : Tropic.Cmp q31 q48 q28 q58) => Tropic.Step.cmp_link _ _ _ _ q57
                                                                       (Tropic.Step.cmp_z q31 q36 q28 q34 q26) (Classical.byContradiction q91) :); have q101 := (Tropic.X.D.negate _ _ _ _ _
                                                                       (Tropic.X.D.small _ false _ true _ _ q98 q93) q100 :); have q105 := (fun (q56 : ¬Tropic.Cmp q31 q48 q28 q27) =>
                                                                       have q102 := (Tropic.X.D.small q31 false q28 false q27 q95 (Tropic.X.NF.atom q31 q27) q56 :); have q104 := (Tropic.X.D.donePos _ _ _ _
                                                                       (Tropic.X.D.plus _ _ _ _ _ _ q102 q101 q103) (Tropic.X.NF.atom q31 q28) :); (Tropic.Step.cmp_z q31 q36 q28 q34 q26 q104 :) :);
                                                                       have q106 := (Tropic.Mag.weak q31 q42 q43 q48 q28 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q31 q42 4 q28 11 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 11 5))
                                                                       (Tropic.spot_intro q31 q42 5 q27 11 rfl rfl) (Classical.byContradiction q105) (Tropic.Step.cmp_z q31 q36 q28 q34 q26) (Tropic.Mag.twoMark q31 q43) :);
                                                                       have q109 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q105) (Tropic.Step.cmp_z q31 q36 q28 q34 q26) :); have q111 := (fun
                                                                       (q108 : Tropic.Cmp q31 q48 q27 q58) => Tropic.Step.cmp_link _ _ _ _ q108 q109 (Classical.byContradiction q91) :); have q112 := (Tropic.X.D.negate _ _ _ _ _
                                                                       (Tropic.X.D.small _ true _ true _ _ q98 q111) q100 :); have q133 := (fun (q107 : ¬Tropic.Cmp q31 q48 q27 q32) => have q119 := (Tropic.X.D.small q31 true q27 true q32 q76
                                                                       (Tropic.X.NF.atom q31 q32) q107 :); have q120 := (Tropic.X.D.negate q31 true q27 q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q75) q119 q83 :);
                                                                       have q125 := (Tropic.X.D.plus _ _ _ _ _ _ q120 (Tropic.X.D.negate _ _ _ _ _ q121 q122) q124 :); have q128 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.plus _ _ _ _ _ _ q112 q113 q118) q125 q127 :); have q130 := (Tropic.X.D.doneNeg _ _ _ _ _ q128 (Tropic.X.NF.atom q31 q27) q129 :);
                                                                       have q131 := (Tropic.Step.sign_zero q31 q27 (trop_hnatCast (q4 (ieval q8 q25))) q130 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q105)
                                                                       (Tropic.Step.cmp_z q31 q36 q28 q34 q26) q131 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q31 q42 5 q27 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q31 q42 1 q32 11 rfl rfl) (Classical.byContradiction q133) q109 (Tropic.Mag.twoMark q31 q43) :); have q135 := (Tropic.Mag.plus _ _ _ _ q49 _
                                                                       (Tropic.Mag.plus _ _ _ _ q106 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q31 q42 0 q34 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q31 q42 4 q28 11 rfl rfl) q26 q37 _ (Tropic.Mag.plus _ _ _ _ q55 _ q135) (@Tropic.checked q31 q42 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q53 q136) :) :); (Classical.byContradiction q138 :) :); have q140 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                       (@Scale.legal_res' z.G q7) q24) q139 (@plot_proof q7 _ q139) :); have q145 := (fun (q142 : NSA.Obj.El q7.obj) => @instMinHy._proof_1 ℝ Real.instMin (hnatCast
                                                                       (q9 q142)) q143 :); have q147 := (fun (q146 : NSA.Obj.El q7.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (q9 q146) :);
                                                                       have q148 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q147 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q16 q10) :); have q149 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                       (fun i => hnatCast (q9 i)) q16 q148 :); have q150 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q143 q7 :);
                                                                       have q151 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q145 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q149 q150) :);
                                                                       have q255 : (∀ (q152 : NSA.Obj.El q7.obj), Scale.Mod z.G (min (hnatCast (q9 q152)) q143)) := (fun (q152 : NSA.Obj.El q7.obj) => let q154 : (Hy ℝ) := hnatCast (q9 q152);
                                                                       let q155 := (min q154 q143 :); let q162 : (Tropic.Basis q31) := { base := 11, env := Tropic.fork q31 2 q161 (Tropic.fork q31 3 q41 (Tropic.fork q31 4 (fun h => q155)
                                                                       fun h => q154)) }; have q165 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q31 q162 2 q160 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q164) :);
                                                                       have q168 := (Tropic.Mag.weak q31 q162 q163 q48 q157 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q31 q162 1 q157 11 rfl rfl) q160 (Tropic.Pack.spot
                                                                       (Nat.pow 11 2)) (Tropic.spot_intro q31 q162 2 q160 11 rfl rfl) (Tropic.Step.cost_lb q31 q157) (Tropic.Step.cmp_z _ _ _ _ q167) (Tropic.Mag.twoMark q31 q163) :);
                                                                       have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q31 _ _ _ (@Tropic.Mag.ofOne q31 _ _ (@Tropic.spot_intro q31 _ 0 q34 11 rfl rfl))) _
                                                                       (Tropic.Mag.plus _ _ _ _ q165 _ q168) :); have q170 := (Tropic.checked q31 q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q162 1 q157 11 rfl rfl) q167 q159 _ q169 q170 :); have q172 := (Tropic.Mag.joinOut _ _ _ _ q171
                                                                       (@Tropic.Mag.forceOut q31 q162 q163 q157 q34 _ (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) q33 _ (@Tropic.spot_intro q31 q162 3 q33 11 rfl rfl) q158 q159 _
                                                                       (@Tropic.Mag.weak q31 q162 q163 q36 q33 _ (@Tropic.spot_intro q31 q162 3 q33 11 rfl rfl) q34 _ (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) (@high_size _ qi1)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q158) (@Tropic.Mag.rightMark q31 q163 _ q36 (Tropic.Mag.rootMark q31 q163))) (@Tropic.checked q31 q162 _ 11 rfl rfl)) :);
                                                                       have q173 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) :); have q174 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.ofUnit _ _ q163 _ q173) _ q165 :); let q177 := (Tropic.Op.sub q31 q154 q155 :); let q179 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q155 (nat_lit 1)
                                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31)) :); have q180 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :);
                                                                       have q184 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q180 q183 :); have q185 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q143 q155)
                                                                       (Tropic.X.NF.atom q31 q143) (Tropic.X.NF.atom q31 q155) q184 :); have q188 := (@Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q31) q182 (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q179) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q181) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31)
                                                                       (⟨1, 0, 0⟩) q179) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) (@Cash.Proof.z (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31)) q187 q180 q69 :); have q205 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31)
                                                                       (⟨1, 0, 0⟩) q179) :); have q206 := (@Cash.Proof.left0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q204 q205 :); let q212 := (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q31) q154
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q31)) :); have q213 := (@Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q212) :); have q214 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q180 q213 :);
                                                                       have q215 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q31 q154 q155) (Tropic.X.NF.atom q31 q154) (Tropic.X.NF.atom q31 q155) q214 :);
                                                                       have q216 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q217 := (@Cash.Proof.both _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ _ _ q216 q180 q69 :); have q220 := (@Cash.Proof.right0 _ (Tropic.X.NF.setup q31) _ _ _ _ _ q216 q205 :);
                                                                       have q230 := (Tropic.X.D.good _ true q154 false _ _ q185 (Tropic.Op.minY q31 q154 q143) :); have q231 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q179
                                                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q232 := (@Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q31) q182 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q179)
                                                                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q179) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q31)) q182 q231 q183 :); have q233 := (@Cash.Proof.aj (Hy ℝ)
                                                                       (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q212) q182 :); have q234 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q232 q233 :); have q237 := (Tropic.X.D.good _ _ q154 _ _ _ q199 (Tropic.Step.of_zero _ _ true q200) :); have q242 := (@Cash.Proof.azr
                                                                       (Hy ℝ) (Tropic.X.NF.setup q31) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q212) :); have q243 := (@Cash.Proof.left1 _
                                                                       (Tropic.X.NF.setup q31) _ _ _ _ _ q187 q242 :); have q245 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q31) q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q254 := (fun
                                                                       (q153 : ¬Scale.Mod z.G q155) => have q192 := (fun (q189 : Tropic.Cmp q31 q48 q155 q157) => have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) _ _ (Tropic.spot_intro q31 q162 4 q155 11 rfl rfl) q153 q159 _ (@Tropic.Mag.plus q31 q162 q163 _ q174 _
                                                                       (@Tropic.Mag.plus q31 q162 q163 _ q168 _ (@Tropic.Mag.weak q31 q162 q163 q48 q155 _ (Tropic.spot_intro q31 q162 4 q155 11 rfl rfl) q157 _
                                                                       (Tropic.spot_intro q31 q162 1 q157 11 rfl rfl) q189 (Tropic.Step.cmp_z q31 q36 q155 q34 q153) (Tropic.Mag.twoMark q31 q163))))
                                                                       (@Tropic.checked q31 q162 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q190) :) :);
                                                                       have q195 := (Tropic.X.D.small q31 false q155 false q157 q194 (Tropic.X.NF.atom q31 q157) q192 :); have q203 := (Tropic.X.D.plus _ _ _ _ _ _ q195
                                                                       (Tropic.X.D.good _ _ q155 _ _ _ q199 q200) q202 :); have q209 := (fun (q178 : ¬Tropic.Good q31 false false q177) =>
                                                                       have q186 := (Tropic.X.D.good _ false q155 true _ _ q185 (Tropic.Op.minComp q31 q154 q143 q178) :); have q207 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.negate _ _ _ _ _ q186 q188) q203 q206 :); have q208 := (Tropic.X.D.donePos _ _ _ _ q207 (Tropic.X.NF.atom q31 q155) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153 q208 :) :); have q211 := (fun (q176 : Tropic.Cmp q31 q48 q155 q177) => Tropic.Step.cmp_link _ _ _ _ q176
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153) (Classical.byContradiction q209) :); have q218 := (Tropic.X.D.negate _ _ _ _ _
                                                                       (Tropic.X.D.small _ false _ true _ _ q215 q211) q217 :); have q222 := (fun (q175 : ¬Tropic.Cmp q31 q48 q155 q154) =>
                                                                       have q219 := (Tropic.X.D.small q31 false q155 false q154 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨1, 0, 0⟩) q212) (Tropic.X.NF.atom q31 q154) q175 :);
                                                                       have q221 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q219 q218 q220) (Tropic.X.NF.atom q31 q155) :);
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153 q221 :) :); have q223 := (Tropic.Mag.weak q31 q162 q163 q48 q155 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                       (Tropic.spot_intro q31 q162 4 q155 11 rfl rfl) q154 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q31 q162 5 q154 11 rfl rfl) (Classical.byContradiction q222)
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153) (Tropic.Mag.twoMark q31 q163) :); have q226 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q222)
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153) :); have q228 := (fun (q225 : Tropic.Cmp q31 q48 q154 q177) => Tropic.Step.cmp_link _ _ _ _ q225 q226
                                                                       (Classical.byContradiction q209) :); have q229 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q215 q228) q217 :); have q249 := (fun
                                                                       (q224 : ¬Tropic.Cmp q31 q48 q154 q157) => have q235 := (Tropic.X.D.small q31 true q154 true q157 q194 (Tropic.X.NF.atom q31 q157) q224 :);
                                                                       have q236 := (Tropic.X.D.negate q31 true q154 q194 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q31) (⟨0, 1, 0⟩) q193) q235 q201 :);
                                                                       have q241 := (Tropic.X.D.plus _ _ _ _ _ _ q236 (Tropic.X.D.negate _ _ _ _ _ q237 q238) q240 :); have q244 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.plus _ _ _ _ _ _ q229 q230 q234) q241 q243 :); have q246 := (Tropic.X.D.doneNeg _ _ _ _ _ q244 (Tropic.X.NF.atom q31 q154) q245 :);
                                                                       have q247 := (Tropic.Step.sign_zero q31 q154 (trop_hnatCast (q9 q152)) q246 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q222)
                                                                       (Tropic.Step.cmp_z q31 q36 q155 q34 q153) q247 :) :); have q250 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q31 q162 5 q154 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q31 q162 1 q157 11 rfl rfl) (Classical.byContradiction q249) q226 (Tropic.Mag.twoMark q31 q163) :); have q251 := (Tropic.Mag.plus _ _ _ _ q168 _
                                                                       (Tropic.Mag.plus _ _ _ _ q223 _ q250) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q31 q162 0 q34 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q31 q162 4 q155 11 rfl rfl) q153 q159 _ (Tropic.Mag.plus _ _ _ _ q174 _ q251) (@Tropic.checked q31 q162 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q172 q252) :) :); (Classical.byContradiction q254 :) :); have q256 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                       (@Scale.legal_res' z.G q7) q151) q255 (@plot_proof q7 _ q255) :); have q257 := (Plot.app (@Scale.legal_div_const z.G q141 q7) q256 :); have q258 := (Plot.app (Plot.app
                                                                       (@Scale.legal_add z.G q7) q140) q257 :); (Plot.app (@Scale.legal_div_const z.G q11 q7) q258 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x =>
                                                                       Scale.R z.G) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn z.G) (fun i k => (Scale.res' z.G (min
                                                                       (hnatCast (q4 i)) q13) (q334 (q4 i)) + Scale.res' z.G (min (hnatCast k) q143) (q408 k) / q141) / q11) q260 :) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (fixed ℕ) → Scale.R z.G) q6 (Space.hom q6 (Space.witness q6)) (fun i => instLawElInternalSpaceDyn
                                                                          (fixed ℕ)) (fun i x => instLawForallHom) (fun i j k => (Scale.res' z.G (min (hnatCast j) q13) (q334 j) + Scale.res' z.G (min (hnatCast k) q143)
                                                                          (q408 k) / q141) / q11) q410 :))

theorem atSix_bounds j : 0 ≤ atSix z j ∧ atSix z j ≤ tier z 6 := by
  unfold atSix Scale.res'; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            let q2 : (Hy ℝ) := hnatCast j
                            let q3 : (Hy ℝ) := hnatCast (EjN 6)
                            let q4 := min q2 q3
                            let q5 := Scale.res z.G q4
                            have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                            let q9 := Ej 6
                            let q10 := Tropic.Step.one q8
                            have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Ej 50) q10) (@Iff.refl _) q6
                            let q12 := Scale.v z.G
                            have q13 := Tropic.Step.cmp_link q8 q12 (Ej 50) q10 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11)
                            let q14 := Scale.R.val (Scale.res z.G q9)
                            let q15 := q9 - q14
                            let q16 := Scale.R.val q5
                            let q17 := Tropic.Op.sub q8 q16 q14
                            let q18 := q4 - q16
                            let q19 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 3 (fun h =>
                                                               Ej 50) fun h => q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q17) (Tropic.fork q8 6 (fun h => q18) fun h => q16)) (Tropic.fork q8 8 (fun h => q4) (Tropic.fork q8 9
                              (fun h => q14) fun h => q2))) }
                            have q20 := Tropic.spot_intro q8 q19 2 (Tropic.Step.cost q8 q9) 11 rfl rfl
                            let q21 := Ej 0
                            let q22 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q21 q9) q12
                            have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q22)
                            have q24 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q23)
                            have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                            have q26 := @Iff.mp _ (¬Tropic.Cmp q8 q21 q9 q10) (@Iff.refl _) q25
                            let q27 := Tropic.Step.two q8
                            have q28 := Tropic.Mag.weak q8 q19 q22 q27 q9 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) (Tropic.Step.cost q8 q9) (Tropic.Pack.spot (Nat.pow 11 2)) q20
                              (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)
                            have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q10 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q24 _ q28)
                            have q30 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                            have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q26 q13 _ q29 q30
                            have q32 := Tropic.Mag.joinOut _ _ _ _ q31 (@Tropic.Mag.forceOut q8 q19 q22 q9 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 3 _ 11 rfl rfl) q11 q13 _
                              (@Tropic.Mag.weak q8 q19 q22 q12 _ _ (@Tropic.spot_intro q8 q19 3 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11)
                              (@Tropic.Mag.rightMark q8 q22 _ q12 (Tropic.Mag.rootMark q8 q22))) (@Tropic.checked q8 q19 _ 11 rfl rfl))
                            have q35 := fun (q33 : ¬Tropic.Cmp q8 q12 q9 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q8 q22 _ q12 q32 (@Tropic.Mag.forceOut q8 q19 q22 q12 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q9 _
                              (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q33 q13 _ q29 q30))
                            have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q9) (Classical.byContradiction q35)
                            have q37 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q10 q15) (@Iff.refl _) q36
                            let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q40
                            have q42 := Tropic.X.D.good q8 true q16 false q2 q41 (Tropic.X.NF.atom q8 q2) (trop_hnatCast j)
                            let q44 := Tropic.Op.sub q8 q2 q4
                            let q49 := Q 510000000
                            have q50 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q21 q49)) (Tropic.Op.eqSub q8 q21 q49) (And.left (And.right (Ej_trigger 0)))
                            have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q49 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 1 (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q8))))
                            have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q51 q52
                            have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q21 q49) (Tropic.X.NF.atom q8 q21) (Tropic.X.NF.atom q8 q49) q53
                            have q55 := Tropic.X.D.good _ _ q49 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                            let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q52
                            have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q21 q9) (Tropic.X.NF.atom q8 q21) (Tropic.X.NF.atom q8 q9) q58
                            have q60 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q21 q9)) (Tropic.Op.leSub q8 q21 q9) (@And.left _ _ (@Ej_trigger _))
                            have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                            have q63 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q61 q57 q62
                            have q64 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q49 _ _ _ q59 q60) q63
                            let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q49 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                            let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56
                            have q67 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66
                            have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66)
                            have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q61 q67 q68
                            have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q65
                            let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q56
                            have q74 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66 q73 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q65 q57 q72
                            have q78 := fun (q48 : ¬Tropic.Promo q8 true q49 q9) => have q70 := (Tropic.X.D.lack q8 q49 true q9 q66 (Tropic.X.NF.atom q8 q9) q48 :); have q75 := (Tropic.X.D.plus _ _ _ _ _ _
                              (Tropic.X.D.negate _ _ _ _ _ q70 q71) (Tropic.X.D.plus _ _ _ _ _ _ q55 q64 q69) q74 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q75 (Tropic.X.NF.atom q8 q49) q51 :);
                              (@Iff.mp (0 < q49) (¬Tropic.Good q8 true true q49) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q49) (@And.left _ _ (@Q_large _)) q76 :)
                            have q82 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q9)) rfl
                            have q88 := fun (q84 : Tropic.Promo q8 true q9 q15) => have q85 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.cmp_z _ _ _ _ q26) :);
                              have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q37 q85 _ (@Tropic.Mag.plus q8 q19 q22 _
                              (@Tropic.Mag.strong q8 q19 q22 q21 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q26 q13) _ (@Tropic.Mag.weak q8 q19 q22 q27 q9 _
                              (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)))
                              (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q86) :)
                            have q89 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q66
                            let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q91 q89
                            have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q14) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q14) q92
                            let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q66 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q90)
                            have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q71 q91 q62
                            have q96 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q9 true q15 q94 q93 q88) q95
                            have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q90
                            have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q73
                            have q101 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q73 q98 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q90) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q73 q91 q100
                            have q105 := fun (q83 : ¬Tropic.Promo q8 true q9 q14) => have q99 := (Tropic.X.D.lack q8 q9 true q14 q98 (Tropic.X.NF.atom q8 q14) q83 :); have q102 := (Tropic.X.D.plus _ _ _ _ _ _
                              (Tropic.X.D.negate _ _ _ _ _ q99 q97) q96 q101 :); have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ q102 (Tropic.X.NF.atom q8 q9) q57 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78) q103 :)
                            have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105)
                            have q107 := Tropic.Step.cmp_link _ q27 _ _ q106 (Tropic.Step.cmp_z _ _ _ _ q26)
                            have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q22)
                            have q109 := Tropic.Mag.weak q8 q19 q22 q12 q14 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q8 q19 9 q14 11 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 11 0))
                              (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q82 q107 q108
                            have q110 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q14 11 rfl rfl) q106 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)
                            have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q116 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q118 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q118
                            have q120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q119
                            have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q120
                            have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q4) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q4) q121
                            have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q120
                            have q130 := Tropic.X.NF.sub q8 q3 q9 (Tropic.Op.sub q8 q3 q9) q119 q66 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q73 q119) (Tropic.Op.subRow q8 q3 q9) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q9) q129
                            have q131 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q3 q9)) (Tropic.Op.eqSub q8 q3 q9) (EjN_cast 6)
                            have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q118
                            have q134 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q73 q119 q66 q133 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                              (Tropic.X.NF.setup q8)) q57 q132 q62
                            have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q4 true _ _ q130 q131) q134
                            have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q133
                            have q137 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q66 q133 q73 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q133 q57 q136
                            let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q116
                            have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q139
                            have q141 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q132 q140
                            have q146 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q41
                            have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q146
                            have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q4) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q4) q147
                            have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q139
                            let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q40
                            have q152 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q41 q139 q151 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q139 q149 q150
                            have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q113 q117 q62
                            have q164 := Tropic.X.D.good _ true q2 false _ _ q122 (Tropic.Op.minY q8 q2 q3)
                            have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q151 q119
                            have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q167 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q116
                            have q168 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q139 q119 q167 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q119 q166 q120
                            have q169 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q168 q165
                            have q172 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q151
                            have q173 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q132 q172
                            have q183 := fun (q81 : ¬Tropic.Cmp q8 q12 q4 q10) => have q127 := (fun (q124 : Tropic.Cmp q8 q27 q4 q9) => have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _
                              (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q81 q13 _ (@Tropic.Mag.plus q8 q19 q22 _ q109 _ (@Tropic.Mag.plus q8 q19 q22 _ q110 _ (@Tropic.Mag.weak q8 q19 q22 q27 q4 _
                              (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q124 (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.twoMark q8 q22)))) (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q125) :) :); have q128 := (Tropic.X.D.small q8 false q4 true q9 q66 (Tropic.X.NF.atom q8 q9) q127 :); have q138 := (Tropic.X.D.plus q8 false q4 q73
                              (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q66 q133) q133 (Tropic.X.D.negate _ _ _ _ _ q128 q71) q135 q137 :); have q143 := (fun (q115 : ¬Tropic.Good q8 false false q44) =>
                              have q123 := (Tropic.X.D.good _ false q4 false _ _ q122 (Tropic.Op.minComp q8 q2 q3 q115) :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q123 q138 q141)
                              (Tropic.X.NF.atom q8 q4) q117 :); (Tropic.Step.cmp_z _ _ _ _ q81 q142 :) :); have q145 := (fun (q114 : Tropic.Cmp q8 q27 q4 q44) => Tropic.Step.cmp_link _ _ _ _ q114 (Tropic.Step.cmp_z _ _ _ _ q81)
                              (Classical.byContradiction q143) :); have q155 := (fun (q111 : ¬Tropic.Cmp q8 q27 q4 q2) => have q112 := (Tropic.X.D.small q8 false q4 true q2 q41 (Tropic.X.NF.atom q8 q2) q111 :);
                              have q153 := (Tropic.X.D.plus q8 false q4 q151 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q41 q139) q139 (Tropic.X.D.negate _ _ _ _ _ q112 q113) (Tropic.X.D.small _ false _ false _ _ q148 q145) q152 :);
                              have q154 := (Tropic.X.D.doneNeg _ _ _ _ _ q153 (Tropic.X.NF.atom q8 q4) q117 :); (Tropic.Step.cmp_z _ _ _ _ q81 q154 :) :); have q156 := (Tropic.Mag.weak q8 q19 q22 q27 q4 (Tropic.Pack.spot (Nat.pow 11 8))
                              (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q8 q19 10 q2 11 rfl rfl) (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81)
                              (Tropic.Mag.twoMark q8 q22) :); have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81) :); have q161 := (fun (q158 : Tropic.Cmp q8 q27 q2 q44) =>
                              Tropic.Step.cmp_link _ _ _ _ q158 q159 (Classical.byContradiction q143) :); have q163 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q148 q161) q162 :); have q178 := (fun
                              (q157 : ¬Tropic.Cmp q8 q27 q2 q9) => have q170 := (Tropic.X.D.small q8 true q2 true q9 q66 (Tropic.X.NF.atom q8 q9) q157 :); have q171 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q170 q71)
                              (@Tropic.X.D.negate q8 _ q2 _ _ (@Tropic.X.D.good q8 _ q2 _ _ _ q130 (@Tropic.Step.of_zero q8 _ _ q131)) q134) q137 :); have q174 := (Tropic.X.D.plus q8 true q2 (@Cash.Proof.node (Hy ℝ)
                              (Tropic.X.NF.setup q8) q151 q119) q133 q151 (Tropic.X.D.plus _ _ _ _ _ _ q163 q164 q169) q171 q173 :); have q175 := (Tropic.X.D.doneNeg _ _ _ _ _ q174 (Tropic.X.NF.atom q8 q2) q149 :);
                              have q176 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast j) q175 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81) q176 :) :);
                              have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 q2 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) (Classical.byContradiction q178) q159 (Tropic.Mag.twoMark q8 q22) :);
                              have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ (Tropic.Mag.plus _ _ _ _ q156 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q81 q13 _ q180 (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q181) :)
                            have q184 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q4) (Classical.byContradiction q183)
                            have q185 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q10 q18) (@Iff.refl _) q184
                            have q194 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q167
                            let q195 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                            have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q197 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q196 q194
                            have q198 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q16) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q16) q197
                            let q199 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q195
                            let q200 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q167
                            have q201 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q196 q166 q62
                            let q204 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q195
                            have q205 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q204
                            have q206 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q166 q205
                            have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q117 q132 q62
                            have q214 := Tropic.X.D.good _ _ q9 _ _ _ q130 (Tropic.Step.of_zero _ _ false q131)
                            have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73
                            have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73)
                            have q218 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q215 q216 q217
                            have q219 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q73
                            have q220 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73 q139 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q73 q117 q219
                            have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204
                            have q229 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204)
                            have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q228 q166 q229
                            have q231 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q204
                            have q232 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q204 q113 q231
                            have q235 := fun (q39 : ¬Tropic.Good q8 true false q16) => have q46 := (fun (q45 : Tropic.Good q8 false false q16) => q39 (Tropic.Step.of_zero q8 q16 false q45) :); have q187 := (Tropic.X.G.lower _ _ _
                              (XRTrop.val z.G q5) rfl q46 :); have q188 := (@Tropic.Mag.weak.{0} q8 q19 q22 q12 q10 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 11 7))
                              (Tropic.spot_intro q8 q19 7 q16 11 rfl rfl) q187 q13 q108 :); have q193 := (fun (q80 : Tropic.Promo q8 true q16 q18) => have q186 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q46 :);
                              have q189 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 7 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q46 (Tropic.Mag.twoMark q8 q22) :);
                              have q190 := (Tropic.Mag.plus q8 q19 q22 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) q188 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q189 :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) _ _
                              (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q185 q186 _ q190 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q191) :) :);
                              have q202 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q16 true q18 q200 q198 q193) q201 :); have q208 := (fun (q79 : ¬Tropic.Promo q8 false q16 q4) => have q203 := (Tropic.X.D.lack q8 q16 false q4 q167
                              (Tropic.X.NF.atom q8 q4) q79 :); have q207 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q203 q202 q206) (Tropic.X.NF.atom q8 q16) :); (q39 q207 :) :); have q209 := (Tropic.Step.promo_sign _ _ _ _
                              (Classical.byContradiction q208) :); have q210 := (Tropic.X.D.good q8 true q9 true q4 q167 (Tropic.X.NF.atom q8 q4) (Tropic.Step.sign_cover _ _ q209) :); have q224 := (fun
                              (q47 : ¬Tropic.Good q8 false false q44) => have q212 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q2 q3 q47) :); have q213 := (Tropic.X.D.negate _ _ _ _ _
                              (Tropic.X.D.good _ _ q9 _ _ _ q122 q212) q211 :); have q221 := (Tropic.X.D.plus q8 true q9 q139 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73) q73 (Tropic.X.D.negate _ _ _ _ _ q210 q166)
                              (Tropic.X.D.plus _ _ _ _ _ _ q213 q214 q218) q220 :); have q222 := (Tropic.X.D.doneNeg _ _ _ _ _ q221 (Tropic.X.NF.atom q8 q9) q57 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78) q222 :) :);
                              have q226 := (fun (q43 : Tropic.Cmp q8 q27 q16 q44) => Tropic.Step.cmp_link _ _ _ _ q43 q46 (Classical.byContradiction q224) :); have q227 := (Tropic.X.D.negate _ _ _ _ _
                              (Tropic.X.D.small _ true _ true _ _ q148 q226) q162 :); have q233 := (Tropic.X.D.plus q8 true q16 q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204) q204 q42
                              (Tropic.X.D.plus _ _ _ _ _ _ q227 q202 q230) q232 :); have q234 := (Tropic.X.D.donePos _ _ _ _ q233 (Tropic.X.NF.atom q8 q16) :); (q39 q234 :)
                            have q236 := @Iff.mpr _ (Tropic.Good q8 true false q16) (@RTrop.le z.G 0 q5) (Classical.byContradiction q235)
                            let q239 := Scale.R.val (tier z 6)
                            have q258 := Tropic.X.D.good _ true q17 false _ _ q122 (Tropic.Op.minY q8 q2 q3)
                            have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119
                            have q260 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q199 q167 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q139 q119) q119 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119) q121 q259
                            have q263 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q17 _ _ _ q130 (@Tropic.Step.of_zero q8 _ _ q131)) q134
                            have q264 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q98 q133
                            have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98)
                            have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q57 q264 q265
                            have q267 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q98
                            have q268 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98 q119 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q98 q132 q267
                            have q269 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q199 q98
                            have q270 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98) q98 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q98) q268 q269
                            have q272 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q91 q205
                            have q273 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q14) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q14) q272
                            have q274 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q196 q97 q62
                            have q281 := fun (q1 : ¬(0 ≤ q5 ∧ q5 ≤ tier z 6)) => have q242 := (fun (q238 : Tropic.Good q8 false false q17) => have q240 := (@Iff.mpr (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14)
                              (Tropic.Step.of_zero _ _ true q238) :); have q241 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 6)) q240) :); (q1 q241 :) :); have q249 := (fun (q245 : q16 = q239) =>
                              have q246 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q14) q245) :); have q247 := (@Iff.mpr (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14) q246 :);
                              have q248 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 6)) q247) :); (q1 q248 :) :); have q250 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q5 (tier z 6)) (Iff.mpr (@Iff.refl _) q249) :);
                              have q252 := (fun (q244 : ¬Tropic.Cmp q8 q12 q10 q17) => @Iff.mp _ (¬¬Grow q12 1 (q16 - q239)) (@Iff.refl _) q250 (@Iff.mpr _ _ (@Iff.refl _) q244) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) (Classical.byContradiction q252) q13 q108 :); have q257 := (fun (q237 : Tropic.Promo q8 false q17 q18) =>
                              have q243 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q237) q242 :); have q254 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) _ _
                              (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q237) q242 (Tropic.Mag.twoMark q8 q22) :); have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q185 q243 _ (Tropic.Mag.plus _ _ _ _ q253 _ q254) (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                              (Tropic.Mag.joinOut _ _ _ _ q32 q255) :) :); have q261 := (Tropic.X.D.plus _ _ _ _ _ _ q258 (Tropic.X.D.lack _ _ _ _ _ q198 q257) q260 :); have q277 := (fun (q38 : ¬Tropic.Promo q8 true q17 q15) =>
                              have q262 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q93 q38) q95 :); have q271 := (Tropic.X.D.plus _ _ _ _ _ _ q261 (Tropic.X.D.plus _ _ _ _ _ _ q262 q263 q266) q270 :); have q275 := (@Iff.mpr
                              (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14) (Tropic.X.D.doneNeg _ _ _ _ _ q271 q273 q274) :); have q276 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 6)) q275) :);
                              (q1 q276 :) :); have q278 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q277) :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) _ _
                              (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q37 (Tropic.Step.cmp_link _ q27 _ _ q278 q242) _ (@Tropic.Mag.plus q8 q19 q22 _ q253 _ (@Tropic.Mag.weak q8 q19 q22 q27 q17 _
                              (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) q278 q242 (Tropic.Mag.twoMark q8 q22))) (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q279) :)
                            exact Classical.byContradiction q281)

theorem atNine_bounds k : 0 ≤ atNine z k ∧ atNine z k ≤ tier z 9 := by
  unfold atNine Scale.res'; (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             let q2 : (Hy ℝ) := hnatCast k
                             let q3 : (Hy ℝ) := hnatCast (EjN 9)
                             let q4 := min q2 q3
                             let q5 := Scale.res z.G q4
                             have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                             let q9 := Ej 9
                             let q10 := Tropic.Step.one q8
                             have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Ej 50) q10) (@Iff.refl _) q6
                             let q12 := Scale.v z.G
                             have q13 := Tropic.Step.cmp_link q8 q12 (Ej 50) q10 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11)
                             let q14 := Scale.R.val (Scale.res z.G q9)
                             let q15 := q9 - q14
                             let q16 := Scale.R.val q5
                             let q17 := Tropic.Op.sub q8 q16 q14
                             let q18 := q4 - q16
                             let q19 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 3
                                                                (fun h => Ej 50) fun h => q15))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q17) (Tropic.fork q8 6 (fun h => q18) fun h => q16)) (Tropic.fork q8 8 (fun h => q4)
                               (Tropic.fork q8 9 (fun h => q14) fun h => q2))) }
                             have q20 := Tropic.spot_intro q8 q19 2 (Tropic.Step.cost q8 q9) 11 rfl rfl
                             let q21 := Ej 0
                             let q22 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q21 q9) q12
                             have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q22)
                             have q24 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q23)
                             have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
                             have q26 := @Iff.mp _ (¬Tropic.Cmp q8 q21 q9 q10) (@Iff.refl _) q25
                             let q27 := Tropic.Step.two q8
                             have q28 := Tropic.Mag.weak q8 q19 q22 q27 q9 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) (Tropic.Step.cost q8 q9) (Tropic.Pack.spot (Nat.pow 11 2)) q20
                               (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)
                             have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q10 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q24 _ q28)
                             have q30 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                             have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q26 q13 _ q29 q30
                             have q32 := Tropic.Mag.joinOut _ _ _ _ q31 (@Tropic.Mag.forceOut q8 q19 q22 q9 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 3 _ 11 rfl rfl) q11 q13 _
                               (@Tropic.Mag.weak q8 q19 q22 q12 _ _ (@Tropic.spot_intro q8 q19 3 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11)
                               (@Tropic.Mag.rightMark q8 q22 _ q12 (Tropic.Mag.rootMark q8 q22))) (@Tropic.checked q8 q19 _ 11 rfl rfl))
                             have q35 := fun (q33 : ¬Tropic.Cmp q8 q12 q9 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q8 q22 _ q12 q32 (@Tropic.Mag.forceOut q8 q19 q22 q12 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q9 _
                               (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q33 q13 _ q29 q30))
                             have q36 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q9) (Classical.byContradiction q35)
                             have q37 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q10 q15) (@Iff.refl _) q36
                             let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q40
                             have q42 := Tropic.X.D.good q8 true q16 false q2 q41 (Tropic.X.NF.atom q8 q2) (trop_hnatCast k)
                             let q44 := Tropic.Op.sub q8 q2 q4
                             let q49 := Q 510000000
                             have q50 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q21 q49)) (Tropic.Op.eqSub q8 q21 q49) (And.left (And.right (Ej_trigger 0)))
                             have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q49 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 1 (@Cash.Proof.eps (Hy ℝ)
                               (Tropic.X.NF.setup q8))))
                             have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q51 q52
                             have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q21 q49) (Tropic.X.NF.atom q8 q21) (Tropic.X.NF.atom q8 q49) q53
                             have q55 := Tropic.X.D.good _ _ q49 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                             let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q52
                             have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q21 q9) (Tropic.X.NF.atom q8 q21) (Tropic.X.NF.atom q8 q9) q58
                             have q60 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q21 q9)) (Tropic.Op.leSub q8 q21 q9) (@And.left _ _ (@Ej_trigger _))
                             have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                             have q63 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q61 q57 q62
                             have q64 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q49 _ _ _ q59 q60) q63
                             let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q49 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                             let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56
                             have q67 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66
                             have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66)
                             have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q61 q67 q68
                             have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q65
                             let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q56
                             have q74 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q65 q66 q73 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q65 q57 q72
                             have q78 := fun (q48 : ¬Tropic.Promo q8 true q49 q9) => have q70 := (Tropic.X.D.lack q8 q49 true q9 q66 (Tropic.X.NF.atom q8 q9) q48 :); have q75 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q70 q71) (Tropic.X.D.plus _ _ _ _ _ _ q55 q64 q69) q74 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q75 (Tropic.X.NF.atom q8 q49) q51 :);
                               (@Iff.mp (0 < q49) (¬Tropic.Good q8 true true q49) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q49) (@And.left _ _ (@Q_large _)) q76 :)
                             have q82 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q9)) rfl
                             have q88 := fun (q84 : Tropic.Promo q8 true q9 q15) => have q85 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.cmp_z _ _ _ _ q26) :);
                               have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q37 q85 _ (@Tropic.Mag.plus q8 q19 q22 _
                               (@Tropic.Mag.strong q8 q19 q22 q21 q10 _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q26 q13) _ (@Tropic.Mag.weak q8 q19 q22 q27 q9 _
                               (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)))
                               (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q86) :)
                             have q89 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q66
                             let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q91 q89
                             have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q14) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q14) q92
                             let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q66 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q90)
                             have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q71 q91 q62
                             have q96 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q9 true q15 q94 q93 q88) q95
                             have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q90
                             have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q73
                             have q101 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q73 q98 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q90) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q73 q91 q100
                             have q105 := fun (q83 : ¬Tropic.Promo q8 true q9 q14) => have q99 := (Tropic.X.D.lack q8 q9 true q14 q98 (Tropic.X.NF.atom q8 q14) q83 :); have q102 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q99 q97) q96 q101 :); have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ q102 (Tropic.X.NF.atom q8 q9) q57 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78) q103 :)
                             have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105)
                             have q107 := Tropic.Step.cmp_link _ q27 _ _ q106 (Tropic.Step.cmp_z _ _ _ _ q26)
                             have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q22)
                             have q109 := Tropic.Mag.weak q8 q19 q22 q12 q14 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q8 q19 9 q14 11 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 11 0))
                               (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q82 q107 q108
                             have q110 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q14 11 rfl rfl) q106 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q22)
                             have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q116 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q118 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q118
                             have q120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q119
                             have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q120
                             have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q4) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q4) q121
                             have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q120
                             have q130 := Tropic.X.NF.sub q8 q3 q9 (Tropic.Op.sub q8 q3 q9) q119 q66 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q73 q119) (Tropic.Op.subRow q8 q3 q9) (Tropic.X.NF.atom q8 q3)
                               (Tropic.X.NF.atom q8 q9) q129
                             have q131 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q3 q9)) (Tropic.Op.eqSub q8 q3 q9) (EjN_cast 9)
                             have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q118
                             have q134 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q73 q119 q66 q133 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                               (Tropic.X.NF.setup q8)) q57 q132 q62
                             have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q4 true _ _ q130 q131) q134
                             have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q133
                             have q137 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q66 q133 q73 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q133 q57 q136
                             let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q116
                             have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q139
                             have q141 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q132 q140
                             have q146 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q41
                             have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q146
                             have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q4) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q4) q147
                             have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q139
                             let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q40
                             have q152 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q41 q139 q151 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q139 q149 q150
                             have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q113 q117 q62
                             have q164 := Tropic.X.D.good _ true q2 false _ _ q122 (Tropic.Op.minY q8 q2 q3)
                             have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q151 q119
                             have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q167 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q116
                             have q168 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q139 q119 q167 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q119 q166 q120
                             have q169 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q168 q165
                             have q172 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q151
                             have q173 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q132 q172
                             have q183 := fun (q81 : ¬Tropic.Cmp q8 q12 q4 q10) => have q127 := (fun (q124 : Tropic.Cmp q8 q27 q4 q9) => have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _
                               (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q81 q13 _ (@Tropic.Mag.plus q8 q19 q22 _ q109 _ (@Tropic.Mag.plus q8 q19 q22 _ q110 _ (@Tropic.Mag.weak q8 q19 q22 q27 q4 _
                               (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) q124 (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.twoMark q8 q22)))) (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q125) :) :); have q128 := (Tropic.X.D.small q8 false q4 true q9 q66 (Tropic.X.NF.atom q8 q9) q127 :); have q138 := (Tropic.X.D.plus q8 false q4 q73
                               (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q66 q133) q133 (Tropic.X.D.negate _ _ _ _ _ q128 q71) q135 q137 :); have q143 := (fun (q115 : ¬Tropic.Good q8 false false q44) =>
                               have q123 := (Tropic.X.D.good _ false q4 false _ _ q122 (Tropic.Op.minComp q8 q2 q3 q115) :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q123 q138 q141)
                               (Tropic.X.NF.atom q8 q4) q117 :); (Tropic.Step.cmp_z _ _ _ _ q81 q142 :) :); have q145 := (fun (q114 : Tropic.Cmp q8 q27 q4 q44) => Tropic.Step.cmp_link _ _ _ _ q114 (Tropic.Step.cmp_z _ _ _ _ q81)
                               (Classical.byContradiction q143) :); have q155 := (fun (q111 : ¬Tropic.Cmp q8 q27 q4 q2) => have q112 := (Tropic.X.D.small q8 false q4 true q2 q41 (Tropic.X.NF.atom q8 q2) q111 :);
                               have q153 := (Tropic.X.D.plus q8 false q4 q151 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q41 q139) q139 (Tropic.X.D.negate _ _ _ _ _ q112 q113) (Tropic.X.D.small _ false _ false _ _ q148 q145) q152 :);
                               have q154 := (Tropic.X.D.doneNeg _ _ _ _ _ q153 (Tropic.X.NF.atom q8 q4) q117 :); (Tropic.Step.cmp_z _ _ _ _ q81 q154 :) :); have q156 := (Tropic.Mag.weak q8 q19 q22 q27 q4 (Tropic.Pack.spot (Nat.pow 11 8))
                               (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q8 q19 10 q2 11 rfl rfl) (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81)
                               (Tropic.Mag.twoMark q8 q22) :); have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81) :); have q161 := (fun (q158 : Tropic.Cmp q8 q27 q2 q44) =>
                               Tropic.Step.cmp_link _ _ _ _ q158 q159 (Classical.byContradiction q143) :); have q163 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q148 q161) q162 :); have q178 := (fun
                               (q157 : ¬Tropic.Cmp q8 q27 q2 q9) => have q170 := (Tropic.X.D.small q8 true q2 true q9 q66 (Tropic.X.NF.atom q8 q9) q157 :); have q171 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q170 q71)
                               (@Tropic.X.D.negate q8 _ q2 _ _ (@Tropic.X.D.good q8 _ q2 _ _ _ q130 (@Tropic.Step.of_zero q8 _ _ q131)) q134) q137 :); have q174 := (Tropic.X.D.plus q8 true q2 (@Cash.Proof.node (Hy ℝ)
                               (Tropic.X.NF.setup q8) q151 q119) q133 q151 (Tropic.X.D.plus _ _ _ _ _ _ q163 q164 q169) q171 q173 :); have q175 := (Tropic.X.D.doneNeg _ _ _ _ _ q174 (Tropic.X.NF.atom q8 q2) q149 :);
                               have q176 := (Tropic.Step.sign_zero q8 q2 (trop_hnatCast k) q175 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) (Tropic.Step.cmp_z _ _ _ _ q81) q176 :) :);
                               have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 q2 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 11 rfl rfl) (Classical.byContradiction q178) q159 (Tropic.Mag.twoMark q8 q22) :);
                               have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ (Tropic.Mag.plus _ _ _ _ q156 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 8 q4 11 rfl rfl) q81 q13 _ q180 (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q181) :)
                             have q184 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q4) (Classical.byContradiction q183)
                             have q185 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q10 q18) (@Iff.refl _) q184
                             have q194 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q167
                             let q195 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                             have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q197 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q196 q194
                             have q198 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q16) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q16) q197
                             let q199 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q195
                             let q200 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q167
                             have q201 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q196 q166 q62
                             let q204 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q195
                             have q205 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q204
                             have q206 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q166 q205
                             have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q117 q132 q62
                             have q214 := Tropic.X.D.good _ _ q9 _ _ _ q130 (Tropic.Step.of_zero _ _ false q131)
                             have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73
                             have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73)
                             have q218 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q215 q216 q217
                             have q219 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q73
                             have q220 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73 q139 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q73 q117 q219
                             have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204
                             have q229 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204)
                             have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q228 q166 q229
                             have q231 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q204
                             have q232 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q151 q204 q41 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q204 q113 q231
                             have q235 := fun (q39 : ¬Tropic.Good q8 true false q16) => have q46 := (fun (q45 : Tropic.Good q8 false false q16) => q39 (Tropic.Step.of_zero q8 q16 false q45) :); have q187 := (Tropic.X.G.lower _ _ _
                               (XRTrop.val z.G q5) rfl q46 :); have q188 := (@Tropic.Mag.weak.{0} q8 q19 q22 q12 q10 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 11 7))
                               (Tropic.spot_intro q8 q19 7 q16 11 rfl rfl) q187 q13 q108 :); have q193 := (fun (q80 : Tropic.Promo q8 true q16 q18) => have q186 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q46 :);
                               have q189 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 7 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q46 (Tropic.Mag.twoMark q8 q22) :);
                               have q190 := (Tropic.Mag.plus q8 q19 q22 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) q188 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q189 :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) _ _
                               (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q185 q186 _ q190 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q191) :) :);
                               have q202 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q16 true q18 q200 q198 q193) q201 :); have q208 := (fun (q79 : ¬Tropic.Promo q8 false q16 q4) => have q203 := (Tropic.X.D.lack q8 q16 false q4 q167
                               (Tropic.X.NF.atom q8 q4) q79 :); have q207 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q203 q202 q206) (Tropic.X.NF.atom q8 q16) :); (q39 q207 :) :);
                               have q209 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q208) :); have q210 := (Tropic.X.D.good q8 true q9 true q4 q167 (Tropic.X.NF.atom q8 q4) (Tropic.Step.sign_cover _ _ q209) :);
                               have q224 := (fun (q47 : ¬Tropic.Good q8 false false q44) => have q212 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q2 q3 q47) :); have q213 := (Tropic.X.D.negate _ _ _ _ _
                               (Tropic.X.D.good _ _ q9 _ _ _ q122 q212) q211 :); have q221 := (Tropic.X.D.plus q8 true q9 q139 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q167 q73) q73 (Tropic.X.D.negate _ _ _ _ _ q210 q166)
                               (Tropic.X.D.plus _ _ _ _ _ _ q213 q214 q218) q220 :); have q222 := (Tropic.X.D.doneNeg _ _ _ _ _ q221 (Tropic.X.NF.atom q8 q9) q57 :); (Tropic.Step.promo_sign _ _ _ _
                               (Classical.byContradiction q78) q222 :) :); have q226 := (fun (q43 : Tropic.Cmp q8 q27 q16 q44) => Tropic.Step.cmp_link _ _ _ _ q43 q46 (Classical.byContradiction q224) :);
                               have q227 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q148 q226) q162 :); have q233 := (Tropic.X.D.plus q8 true q16 q41 (@Cash.Proof.node (Hy ℝ)
                               (Tropic.X.NF.setup q8) q151 q204) q204 q42 (Tropic.X.D.plus _ _ _ _ _ _ q227 q202 q230) q232 :); have q234 := (Tropic.X.D.donePos _ _ _ _ q233 (Tropic.X.NF.atom q8 q16) :); (q39 q234 :)
                             have q236 := @Iff.mpr _ (Tropic.Good q8 true false q16) (@RTrop.le z.G 0 q5) (Classical.byContradiction q235)
                             let q239 := Scale.R.val (tier z 9)
                             have q258 := Tropic.X.D.good _ true q17 false _ _ q122 (Tropic.Op.minY q8 q2 q3)
                             have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119
                             have q260 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q199 q167 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q139 q119) q119 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119) q121 q259
                             have q263 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q17 _ _ _ q130 (@Tropic.Step.of_zero q8 _ _ q131)) q134
                             have q264 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q98 q133
                             have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98)
                             have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q57 q264 q265
                             have q267 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q98
                             have q268 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98 q119 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q98 q132 q267
                             have q269 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q199 q98
                             have q270 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q199 q119 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q133 q98) q98 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q199 q98) q268 q269
                             have q272 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q91 q205
                             have q273 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q14) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q14) q272
                             have q274 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q196 q97 q62
                             have q281 := fun (q1 : ¬(0 ≤ q5 ∧ q5 ≤ tier z 9)) => have q242 := (fun (q238 : Tropic.Good q8 false false q17) => have q240 := (@Iff.mpr (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14)
                               (Tropic.Step.of_zero _ _ true q238) :); have q241 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 9)) q240) :); (q1 q241 :) :); have q249 := (fun (q245 : q16 = q239) =>
                               have q246 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 q14) q245) :); have q247 := (@Iff.mpr (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14) q246 :);
                               have q248 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 9)) q247) :); (q1 q248 :) :); have q250 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q5 (tier z 9)) (Iff.mpr (@Iff.refl _) q249) :);
                               have q252 := (fun (q244 : ¬Tropic.Cmp q8 q12 q10 q17) => @Iff.mp _ (¬¬Grow q12 1 (q16 - q239)) (@Iff.refl _) q250 (@Iff.mpr _ _ (@Iff.refl _) q244) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _
                               (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) (Classical.byContradiction q252) q13 q108 :); have q257 := (fun (q237 : Tropic.Promo q8 false q17 q18) =>
                               have q243 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q237) q242 :); have q254 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) _ _
                               (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q237) q242 (Tropic.Mag.twoMark q8 q22) :); have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q8 q19 6 q18 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q185 q243 _ (Tropic.Mag.plus _ _ _ _ q253 _ q254) (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                               (Tropic.Mag.joinOut _ _ _ _ q32 q255) :) :); have q261 := (Tropic.X.D.plus _ _ _ _ _ _ q258 (Tropic.X.D.lack _ _ _ _ _ q198 q257) q260 :); have q277 := (fun (q38 : ¬Tropic.Promo q8 true q17 q15) =>
                               have q262 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q93 q38) q95 :); have q271 := (Tropic.X.D.plus _ _ _ _ _ _ q261 (Tropic.X.D.plus _ _ _ _ _ _ q262 q263 q266) q270 :); have q275 := (@Iff.mpr
                               (q16 ≤ q239) (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q14) (Tropic.X.D.doneNeg _ _ _ _ _ q271 q273 q274) :); have q276 := (And.intro q236 (Iff.mpr (@RTrop.le z.G q5 (tier z 9)) q275) :);
                               (q1 q276 :) :); have q278 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q277) :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) _ _
                               (Tropic.spot_intro q8 q19 0 q10 11 rfl rfl) q37 (Tropic.Step.cmp_link _ q27 _ _ q278 q242) _ (@Tropic.Mag.plus q8 q19 q22 _ q253 _ (@Tropic.Mag.weak q8 q19 q22 q27 q17 _
                               (Tropic.spot_intro q8 q19 5 q17 11 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 4 q15 11 rfl rfl) q278 q242 (Tropic.Mag.twoMark q8 q22))) (@Tropic.checked q8 q19 _ 11 rfl rfl) :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q279) :)
                             exact Classical.byContradiction q281)

set_option maxHeartbeats 4000000 in
theorem atSix_step {j} (h : j < EjN 6) : atSix z (j+1) = atSix z j + 1 := by
  have g : (j:ℝˢ)+1 ≤ EjN 6 := by exact_mod_cast (show j+1 ≤ EjN 6 by (suffices q0 : ∀ {j : ℕ} (capture : ℕ), j < capture → j + 1 ≤ capture from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (EjN 6) q4) =>
                                                                            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 6) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
                                                                            have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q12 :);
                                                                            have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :);
                                                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 6) _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                                            have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _
                                                                            (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                            (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                                          exact Transfer.doneClose _ _ q24); clear j h; intro j capture h); exact h)
  unfold atSix Scale.res'
  rw [hnatCast_add,hnatCast_one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (EjN 6)
   let q3 := min (hnatCast j + 1) q2
   let q4 := Scale.res z.G q3
   let q5 : (Hy ℝ) := hnatCast j
   let q6 := min q5 q2
   let q7 := Scale.res z.G q6
   let q8 := q7 + 1
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Ej 6
   let q13 := Tropic.Step.one q11
   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Ej 50) q13) (@Iff.refl _) q9
   let q15 := Scale.v z.G
   have q16 := Tropic.Step.cmp_link q11 q15 (Ej 50) q13 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q17 := Tropic.Step.cost q11 q12
   let q18 := Scale.R.val q7
   let q19 := q6 - q18
   let q20 := Scale.R.val q4
   let q21 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val z.G 1)
   let q22 := Tropic.Op.sub q11 q20 q21
   let q23 := q3 - q20
   let q24 := q5 + 1
   let q25 := Tropic.Op.sub q11 q24 q2
   let q26 : (Tropic.Basis q11) := { base := 11, env := Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q12) (Tropic.fork q11 2 (fun h => q17) (Tropic.fork q11 3 (fun h => Ej 50) fun h => q19)))
                                       (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q22) (Tropic.fork q11 6 (fun h => q6) fun h => q23)) (Tropic.fork q11 8 (fun h => q3) (Tropic.fork q11 9 (fun h => q25) fun h => q20))) }
   let q27 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Ej 0) q12) q15
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q27)
   have q29 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q26 2 q17 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q28)
   have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) q12 q13) (@Iff.refl _) q30
   let q32 := Tropic.Step.two q11
   have q33 := Tropic.Mag.weak q11 q26 q27 q32 q12 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q11 q26 2 q17 11 rfl rfl)
     (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q11 q27)
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q13 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q33)
   have q35 := Tropic.checked q11 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) q31 q16 _ q34 q35
   have q37 := Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q11 q26 q27 q12 q13 _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 3 _ 11 rfl rfl) q14 q16 _ (@Tropic.Mag.weak q11 q26 q27 q15 _ _
     (@Tropic.spot_intro q11 q26 3 _ 11 rfl rfl) q13 _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q11 q27 _ q15 (Tropic.Mag.rootMark q11 q27)))
     (@Tropic.checked q11 q26 _ 11 rfl rfl))
   let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q44
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q44
   have q50 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q52
   have q54 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q53 q48
   have q55 := Tropic.X.NF.add _ q5 q13 q24 _ _ _ rfl (Tropic.X.NF.atom q11 q5) (Tropic.X.NF.one q11) q54
   have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q53
   have q57 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q53
   let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q59 q57
   have q61 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q60 q56
   have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q24 q3) q55 (Tropic.X.NF.atom q11 q3) q61
   let q64 := Tropic.Op.sub q11 q24 q3
   have q65 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q48
   let q66 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q67 q65
   have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q68 q56
   have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q24 q2) q55 (Tropic.X.NF.atom q11 q2) q69
   have q71 := @Iff.mp _ (Tropic.Good q11 true true q25) (Tropic.Op.leSub q11 q24 q2) g
   have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q74 q67 q73
   have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q75 q72 q73
   have q77 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q64 _ _ _ q70 q71) q76
   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q66
   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q78
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q59 q79
   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q3) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q3) q80
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q58
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q66
   let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q58
   have q87 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84 q85 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q83 q59 q73
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q89
   have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q83 q90
   let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q52
   have q93 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q92 q86
   let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92
   have q95 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q91 q93 q95
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92 q84 q53 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q98 q99 q73
   let q101 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q53
   have q102 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94 q48 q101 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q97 q100 q73
   have q105 := fun (q63 : ¬Tropic.Good q11 false false q64) => have q82 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q11 q24 q2 q63) :); have q88 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q64 _ _ _ q81 q82) q87 :);
     have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q88 q96) q62 q102 :); have q104 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q11 q24 q2) q103 :); (q63 q104 :)
   have q106 := Tropic.X.D.good _ false q6 true _ _ q62 (Classical.byContradiction q105)
   have q107 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q59 q72 q73
   have q108 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q48 q101 q89 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q74 q107 q73
   have q109 := Tropic.X.D.negate q11 false q6 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q101) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94) q106 q108
   have q112 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl)
   have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q112) _ q29
   have q118 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q118 rfl
   have q120 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q121 := Tropic.X.NF.scale q11 q13 2 q48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) 0 2 1 0 rfl (Tropic.Op.castRow q11 2) (Tropic.X.NF.one q11) q119
   have q124 := fun (q122 : ¬Tropic.Good q11 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.sign_cover _ _ q122)
   have q125 := Tropic.X.D.good _ _ q13 _ _ _ q121 (Classical.byContradiction q124)
   have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
   have q127 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q125 q126) (Tropic.X.NF.one q11)
   have q128 := Tropic.X.D.good _ _ q25 _ q13 _ (Tropic.X.NF.one q11) q127
   have q129 := Tropic.X.D.good q11 true q25 false q5 q53 (Tropic.X.NF.atom q11 q5) (trop_hnatCast j)
   let q130 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q78
   let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q130
   have q134 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) q78 q133 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q78 q131 q132
   have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q12) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q12) q134
   have q136 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q12) (@EjN_cast _))
   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q131 q83 q73
   have q138 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q135 q136) q137
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q85
   have q143 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q11) q133 q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q85 q131 q142
   have q144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q85
   have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q85) q53
   have q146 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q144 q145
   have q161 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q132
   have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q84
   have q163 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q84 q53 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q84 q99 q162
   have q164 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84
   let q165 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84
   have q166 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q78) q92 q48 q101 q78 q84 q165 q161 q163 q164
   have q168 := Tropic.X.D.good _ false q3 true _ _ q135 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q12) (@EjN_cast _))
   have q170 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q84
   have q171 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q84 q83 q170
   have q179 := fun (q111 : ¬Tropic.Cmp q11 q15 q3 q13) => have q156 := (fun (q115 : Tropic.Cmp q11 q32 q3 q25) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) _ _
     (Tropic.spot_intro q11 q26 9 q25 11 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q11 q27) :); have q150 := (fun (q117 : ¬Tropic.Cmp q11 q32 q25 q12) => have q139 := (Tropic.X.D.small q11 true q25 true q12 q133
     (Tropic.X.NF.atom q11 q12) q117 :); have q141 := (Tropic.X.D.negate q11 true q25 q133 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) q139 q140 :); have q147 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q128 q129 q56) (Tropic.X.D.plus _ _ _ _ _ _ q141 q138 q143) q146 :); have q148 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q147 q70) q71 :); (Tropic.Step.cmp_link _ _ _ _ q115
     (Tropic.Step.cmp_z _ _ _ _ q111) q148 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _ q115 (Tropic.Step.cmp_z _ _ _ _ q111) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 9 q25 11 rfl rfl) _ _
     (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) (Classical.byContradiction q150) q151 (Tropic.Mag.twoMark q11 q27) :); have q153 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q116 _ q152) :);
     have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) q111 q16 _ (Tropic.Mag.plus _ _ _ _ q113 _ q153) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q154) :) :); have q157 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q70 q156) q76 :); have q160 := (fun (q158 : Tropic.Cmp q11 q32 q3 q64) =>
     Tropic.Step.cmp_link _ _ _ _ q158 (Tropic.Step.cmp_z _ _ _ _ q111) (Classical.byContradiction q105) :); have q167 := (Tropic.X.D.plus _ _ _ _ _ _ q157 (Tropic.X.D.small _ false _ false _ _ q62 q160) q166 :); have q174 := (fun
     (q114 : ¬Tropic.Cmp q11 q32 q3 q12) => have q169 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q11 _ q3 q133 _ (@Tropic.X.D.small q11 _ q3 _ q12 q133 (Tropic.X.NF.atom q11 q12) q114) q140)
     (Tropic.X.D.negate _ _ _ _ _ q168 q137) q143 :); have q172 := (Tropic.X.D.plus q11 false q3 q165 q85 q84 q167 q169 q171 :); have q173 := (Tropic.X.D.doneNeg _ _ _ _ _ q172 (Tropic.X.NF.atom q11 q3) q59 :);
     (Tropic.Step.cmp_z _ _ _ _ q111 q173 :) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) (Classical.byContradiction q174)
     (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q11 q27) :); have q176 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q33 _ q175) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) q111 q16 _ q176 (@Tropic.checked q11 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q177) :)
   have q180 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q3) (Classical.byContradiction q179)
   have q181 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q23) (@Iff.refl _) q180
   have q186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q86
   have q188 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q86 q49 q45 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q86 q186 q187
   let q189 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q49
   have q190 := Tropic.X.NF.sub q11 q3 q20 q23 q86 q45 q189 (Tropic.Op.subRow q11 q3 q20) (Tropic.X.NF.atom q11 q3) (Tropic.X.NF.atom q11 q20) q188
   have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q98 q186 q73
   let q196 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q198 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q197 q57
   have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q5 q6) (Tropic.X.NF.atom q11 q5) (Tropic.X.NF.atom q11 q6) q198
   have q200 := Tropic.X.D.good _ true q13 false _ _ q199 (Tropic.Op.minX q11 q5 q2)
   have q201 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q197 q79
   have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q6) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q6) q201
   have q203 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q83 q197 q73
   have q205 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q85 q53
   let q206 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q196
   let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q196
   let q208 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q53
   have q209 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q85 q206 q208 q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q85 q53) q198 q205
   have q210 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q11 _ q13 _ q25 _ q70 q71) q76
   have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q91 q99 q90
   have q215 := fun (q195 : ¬Tropic.Cmp q11 q32 q13 (Tropic.Op.sub q11 q2 q6)) => have q204 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q202 q195) q203 :); have q212 := (Tropic.X.D.plus _ _ _ _ _ _ q210
     (Tropic.X.D.plus _ _ _ _ _ _ q200 q204 q209) q211 :); have q213 := (Tropic.X.D.doneNeg _ _ _ _ _ q212 (Tropic.X.NF.one q11) q97 :);
     (Tropic.Step.cmp_link q11 q15 (Ej 50) q13 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.sign_zero _ _ q127 q213) :)
   have q217 := fun (q194 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q5 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q215) q16 (Tropic.Op.minComp q11 q5 q2 q194)
   have q218 := Tropic.X.D.good _ _ q6 _ _ _ q199 (Classical.byContradiction q217)
   have q219 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53
   let q220 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53
   have q221 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q84 q220
   have q222 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q219 q221
   let q223 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q220
   have q224 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223
   have q225 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q222 q224
   have q226 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q45
   have q227 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q45 q99 q226
   have q228 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q45
   have q229 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92 q84 q220 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q45 q45 q98 q227 q228
   have q230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45
   let q231 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45
   have q232 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223 q94 q45 q231 q229 q230
   have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231
   have q234 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223) q231 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231) q232 q233
   have q236 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q207
   have q237 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45 q49 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q207 q186 q236
   have q238 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q207
   have q239 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49 q89 q231 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q207 q207 q74 q237 q238
   have q244 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q27)
   have q249 := fun (q38 : ¬Tropic.Cmp q11 q15 q6 q13) => have q42 := (fun (q40 : Tropic.Cmp q11 q32 q6 q13) => have q41 := (Tropic.Mag.joinOut _ _ _ _ q37 (@Tropic.Mag.forceOut q11 q26 q27 q15 q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16 _ (@Tropic.Mag.weak q11 q26 q27 q32 q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q40 (@Tropic.Step.cmp_z q11 q15 q6 q13 q38) (Tropic.Mag.twoMark q11 q27)) (@Tropic.checked q11 q26 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q41 :) :);
     have q43 := (Tropic.X.D.small _ false _ false q13 _ (Tropic.X.NF.one q11) q42 :); have q185 := (fun (q110 : Tropic.Cmp q11 q32 q6 q23) => have q182 := (Tropic.Step.cmp_link _ _ _ _ q110 (Tropic.Step.cmp_z _ _ _ _ q38) :);
     have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q181 q182 _ (@Tropic.Mag.plus q11 q26 q27 _ (@Tropic.Mag.strong q11 q26 q27 q15 q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16) _ (@Tropic.Mag.weak q11 q26 q27 q32 q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q23 _
     (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) q110 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q11 q27))) (@Tropic.checked q11 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q183) :) :);
     have q191 := (Tropic.X.D.small q11 false q6 true q23 q189 q190 q185 :); have q193 := (Tropic.X.D.negate q11 false q6 q189 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q45) q191 q192 :);
     have q235 := (Tropic.X.D.plus _ _ _ _ _ _ q109 (Tropic.X.D.plus _ _ _ _ _ _ q193 q218 q225) q234 :); have q242 := (fun (q39 : ¬Tropic.Cmp q11 q32 q6 q20) => have q46 := (Tropic.X.D.small q11 false q6 true q20 q45
     (Tropic.X.NF.atom q11 q20) q39 :); have q51 := (Tropic.X.D.plus _ _ _ _ _ _ q43 (Tropic.X.D.negate _ _ _ _ _ q46 q47) q50 :); have q240 := (Tropic.X.D.plus q11 false q6 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231) q207 q51 q235 q239 :); have q241 := (Tropic.X.D.doneNeg _ _ _ _ _ q240 (Tropic.X.NF.atom q11 q6) q197 :); (Tropic.Step.cmp_z _ _ _ _ q38 q241 :) :);
     have q243 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q245 := (Tropic.Mag.weak q11 q26 q27 q15 q20 (Tropic.Pack.spot (Nat.pow 11 10))
     (Tropic.spot_intro q11 q26 10 q20 11 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val z.G q4) rfl) q243 q244 :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 10 q20 11 rfl rfl) (Classical.byContradiction q242) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q11 q27) :);
     have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16 _ (Tropic.Mag.plus _ _ _ _ q245 _ q246) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q247) :)
   have q250 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q249)
   have q251 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q19) (@Iff.refl _) q250
   have q257 := Tropic.X.G.sub _ _ _ q21 _ (XRTrop.val z.G q4) (XRTrop.val z.G q8) (Tropic.Op.subRow q11 q20 q21)
   have q258 := Tropic.spot_intro q11 q26 0 q13 11 rfl rfl
   have q259 := Tropic.spot_intro q11 q26 5 q22 11 rfl rfl
   have q267 := Tropic.X.D.good _ false q22 true _ _ q62 (Classical.byContradiction q105)
   have q268 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q92 q45
   let q269 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q45 q92
   have q270 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q269
   have q271 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q98 q268 q270
   have q272 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q269
   have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q271 q272
   have q275 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q206
   let q276 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q278 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q277 q275
   have q279 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q6 q18) (Tropic.X.NF.atom q11 q6) (Tropic.X.NF.atom q11 q18) q278
   let q280 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q276
   have q282 := Tropic.X.D.good _ _ q22 _ _ _ q199 (Classical.byContradiction q217)
   have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q280 q53
   have q284 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q280 q206 q208 q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q280 q53) q198 q283
   have q285 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q280
   have q286 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q99 q226
   have q287 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q280) q45
   have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q285 q286 q287
   have q290 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q276) q48
   have q291 := Tropic.X.NF.add _ q18 q13 q21 _ _ _ (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q11 q18) (Tropic.X.NF.one q11) q290
   have q292 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q97 q277 q73
   have q293 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q292 q228
   have q294 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q20 q21) (Tropic.X.NF.atom q11 q20) q291 q293
   have q300 := fun (q1 : ¬q4 = q8) => have q256 := (fun (q254 : Tropic.Good q11 false false q22) => q1 (@Iff.mpr _ _ (@RTrop.eq z.G q4 q8) (@Iff.mpr _ _ (Tropic.Op.eqSub q11 q20 q21) q254)) :);
     have q260 := (Tropic.X.G.lower _ _ _ q257 rfl q256 :); have q261 := (Tropic.Mag.weak q11 q26 q27 q15 q13 (Tropic.Pack.spot (Nat.pow 11 0)) q258 q22 (Tropic.Pack.spot (Nat.pow 11 5)) q259 q260 q16 q244 :); have q265 := (fun
     (q253 : Tropic.Cmp q11 q32 q22 q23) => have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q259 _ _ (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) q253 q256 (Tropic.Mag.twoMark q11 q27) :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q181 (Tropic.Step.cmp_link _ _ _ _ q253 q256) _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q263) :) :); have q266 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q190 q265) q192 :); have q274 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q267 q108) q266 q273 :); have q296 := (fun (q252 : ¬Tropic.Cmp q11 q32 q22 q19) => have q281 := (Tropic.X.D.small q11 false q22 false q19 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q11) q280 q206) q279 q252 :); have q289 := (Tropic.X.D.plus _ _ _ _ _ _ q274 (Tropic.X.D.plus _ _ _ _ _ _ q282 q281 q284) q288 :); have q295 := (@Iff.mpr (q20 = Scale.R.val q8) (Tropic.Good q11 false false q22)
     (Tropic.Op.eqSub q11 q20 q21) (Tropic.X.D.donePos _ _ _ _ q289 q294) :); (q1 (Iff.mpr (@RTrop.eq z.G q4 q8) q295) :) :); have q297 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) q256 :);
     have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q251 q297 _ (@Tropic.Mag.plus q11 q26 q27 _ q261 _
     (@Tropic.Mag.weak q11 q26 q27 q32 q22 _ q259 q19 _ (Tropic.spot_intro q11 q26 4 q19 11 rfl rfl) (Classical.byContradiction q296) q256 (Tropic.Mag.twoMark q11 q27))) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q298) :)
   exact Classical.byContradiction q300)

set_option maxHeartbeats 4000000 in
theorem atNine_step {k} (h : k < EjN 9) : atNine z (k+1) = atNine z k + 1 := by
  have g : (k:ℝˢ)+1 ≤ EjN 9 := by exact_mod_cast (show k+1 ≤ EjN 9 by (suffices q0 : ∀ {k : ℕ} (capture : ℕ), k < capture → k + 1 ≤ capture from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (EjN 9) q4) =>
                                                                            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
                                                                            have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q12 :);
                                                                            have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :);
                                                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                                            have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _
                                                                            (q10 q17)) :); (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                            (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                                          exact Transfer.doneClose _ _ q24); clear k h; intro k capture h); exact h)
  unfold atNine Scale.res'
  rw [hnatCast_add,hnatCast_one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (EjN 9)
   let q3 := min (hnatCast k + 1) q2
   let q4 := Scale.res z.G q3
   let q5 : (Hy ℝ) := hnatCast k
   let q6 := min q5 q2
   let q7 := Scale.res z.G q6
   let q8 := q7 + 1
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Ej 9
   let q13 := Tropic.Step.one q11
   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Ej 50) q13) (@Iff.refl _) q9
   let q15 := Scale.v z.G
   have q16 := Tropic.Step.cmp_link q11 q15 (Ej 50) q13 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q17 := Tropic.Step.cost q11 q12
   let q18 := Scale.R.val q7
   let q19 := q6 - q18
   let q20 := Scale.R.val q4
   let q21 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val z.G 1)
   let q22 := Tropic.Op.sub q11 q20 q21
   let q23 := q3 - q20
   let q24 := q5 + 1
   let q25 := Tropic.Op.sub q11 q24 q2
   let q26 : (Tropic.Basis q11) := { base := 11, env := Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q12) (Tropic.fork q11 2 (fun h => q17) (Tropic.fork q11 3 (fun h => Ej 50) fun h => q19)))
                                       (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q22) (Tropic.fork q11 6 (fun h => q6) fun h => q23)) (Tropic.fork q11 8 (fun h => q3) (Tropic.fork q11 9 (fun h => q25) fun h => q20))) }
   let q27 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Ej 0) q12) q15
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q27)
   have q29 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q26 2 q17 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q28)
   have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) q12 q13) (@Iff.refl _) q30
   let q32 := Tropic.Step.two q11
   have q33 := Tropic.Mag.weak q11 q26 q27 q32 q12 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q11 q26 2 q17 11 rfl rfl)
     (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q11 q27)
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q13 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q33)
   have q35 := Tropic.checked q11 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) q31 q16 _ q34 q35
   have q37 := Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q11 q26 q27 q12 q13 _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 3 _ 11 rfl rfl) q14 q16 _ (@Tropic.Mag.weak q11 q26 q27 q15 _ _
     (@Tropic.spot_intro q11 q26 3 _ 11 rfl rfl) q13 _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q11 q27 _ q15 (Tropic.Mag.rootMark q11 q27)))
     (@Tropic.checked q11 q26 _ 11 rfl rfl))
   let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q44
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q44
   have q50 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q52
   have q54 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q53 q48
   have q55 := Tropic.X.NF.add _ q5 q13 q24 _ _ _ rfl (Tropic.X.NF.atom q11 q5) (Tropic.X.NF.one q11) q54
   have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q53
   have q57 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q53
   let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q59 q57
   have q61 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q60 q56
   have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q24 q3) q55 (Tropic.X.NF.atom q11 q3) q61
   let q64 := Tropic.Op.sub q11 q24 q3
   have q65 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q48
   let q66 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q67 q65
   have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q68 q56
   have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q24 q2) q55 (Tropic.X.NF.atom q11 q2) q69
   have q71 := @Iff.mp _ (Tropic.Good q11 true true q25) (Tropic.Op.leSub q11 q24 q2) g
   have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q74 q67 q73
   have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q75 q72 q73
   have q77 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q64 _ _ _ q70 q71) q76
   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q66
   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q78
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q59 q79
   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q3) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q3) q80
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q58
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q66
   let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q58
   have q87 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84 q85 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q83 q59 q73
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q89
   have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q83 q90
   let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q52
   have q93 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q92 q86
   let q94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92
   have q95 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q91 q93 q95
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92 q84 q53 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q98 q99 q73
   let q101 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q53
   have q102 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94 q48 q101 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q97 q100 q73
   have q105 := fun (q63 : ¬Tropic.Good q11 false false q64) => have q82 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q11 q24 q2 q63) :); have q88 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q64 _ _ _ q81 q82) q87 :);
     have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q77 q88 q96) q62 q102 :); have q104 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX q11 q24 q2) q103 :); (q63 q104 :)
   have q106 := Tropic.X.D.good _ false q6 true _ _ q62 (Classical.byContradiction q105)
   have q107 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q59 q72 q73
   have q108 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q48 q101 q89 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q74 q107 q73
   have q109 := Tropic.X.D.negate q11 false q6 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q101) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94) q106 q108
   have q112 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl)
   have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q112) _ q29
   have q118 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q118 rfl
   have q120 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q121 := Tropic.X.NF.scale q11 q13 2 q48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) 0 2 1 0 rfl (Tropic.Op.castRow q11 2) (Tropic.X.NF.one q11) q119
   have q124 := fun (q122 : ¬Tropic.Good q11 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.sign_cover _ _ q122)
   have q125 := Tropic.X.D.good _ _ q13 _ _ _ q121 (Classical.byContradiction q124)
   have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
   have q127 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q125 q126) (Tropic.X.NF.one q11)
   have q128 := Tropic.X.D.good _ _ q25 _ q13 _ (Tropic.X.NF.one q11) q127
   have q129 := Tropic.X.D.good q11 true q25 false q5 q53 (Tropic.X.NF.atom q11 q5) (trop_hnatCast k)
   let q130 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q78
   let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q130
   have q134 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) q78 q133 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q78 q131 q132
   have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q12) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q12) q134
   have q136 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q12) (@EjN_cast _))
   have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q131 q83 q73
   have q138 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q135 q136) q137
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q85
   have q143 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q11) q133 q85 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q85 q131 q142
   have q144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q48 q85
   have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q85) q53
   have q146 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q144 q145
   have q161 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q132
   have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q84
   have q163 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q84 q53 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q84 q99 q162
   have q164 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84
   let q165 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84
   have q166 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q78) q92 q48 q101 q78 q84 q165 q161 q163 q164
   have q168 := Tropic.X.D.good _ false q3 true _ _ q135 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q2 q12) (@EjN_cast _))
   have q170 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q84
   have q171 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) q78 q84 q85 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q84 q83 q170
   have q179 := fun (q111 : ¬Tropic.Cmp q11 q15 q3 q13) => have q156 := (fun (q115 : Tropic.Cmp q11 q32 q3 q25) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) _ _
     (Tropic.spot_intro q11 q26 9 q25 11 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q11 q27) :); have q150 := (fun (q117 : ¬Tropic.Cmp q11 q32 q25 q12) => have q139 := (Tropic.X.D.small q11 true q25 true q12 q133
     (Tropic.X.NF.atom q11 q12) q117 :); have q141 := (Tropic.X.D.negate q11 true q25 q133 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q130) q139 q140 :); have q147 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q128 q129 q56) (Tropic.X.D.plus _ _ _ _ _ _ q141 q138 q143) q146 :); have q148 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q147 q70) q71 :); (Tropic.Step.cmp_link _ _ _ _ q115
     (Tropic.Step.cmp_z _ _ _ _ q111) q148 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _ q115 (Tropic.Step.cmp_z _ _ _ _ q111) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 9 q25 11 rfl rfl) _ _
     (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) (Classical.byContradiction q150) q151 (Tropic.Mag.twoMark q11 q27) :); have q153 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q116 _ q152) :);
     have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) q111 q16 _ (Tropic.Mag.plus _ _ _ _ q113 _ q153) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q154) :) :); have q157 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q70 q156) q76 :); have q160 := (fun (q158 : Tropic.Cmp q11 q32 q3 q64) =>
     Tropic.Step.cmp_link _ _ _ _ q158 (Tropic.Step.cmp_z _ _ _ _ q111) (Classical.byContradiction q105) :); have q167 := (Tropic.X.D.plus _ _ _ _ _ _ q157 (Tropic.X.D.small _ false _ false _ _ q62 q160) q166 :); have q174 := (fun
     (q114 : ¬Tropic.Cmp q11 q32 q3 q12) => have q169 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q11 _ q3 q133 _ (@Tropic.X.D.small q11 _ q3 _ q12 q133 (Tropic.X.NF.atom q11 q12) q114) q140)
     (Tropic.X.D.negate _ _ _ _ _ q168 q137) q143 :); have q172 := (Tropic.X.D.plus q11 false q3 q165 q85 q84 q167 q169 q171 :); have q173 := (Tropic.X.D.doneNeg _ _ _ _ _ q172 (Tropic.X.NF.atom q11 q3) q59 :);
     (Tropic.Step.cmp_z _ _ _ _ q111 q173 :) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 11 rfl rfl) (Classical.byContradiction q174)
     (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.Mag.twoMark q11 q27) :); have q176 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q33 _ q175) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 8 q3 11 rfl rfl) q111 q16 _ q176 (@Tropic.checked q11 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q177) :)
   have q180 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q3) (Classical.byContradiction q179)
   have q181 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q23) (@Iff.refl _) q180
   have q186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q86
   have q188 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q86 q49 q45 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q86 q186 q187
   let q189 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q49
   have q190 := Tropic.X.NF.sub q11 q3 q20 q23 q86 q45 q189 (Tropic.Op.subRow q11 q3 q20) (Tropic.X.NF.atom q11 q3) (Tropic.X.NF.atom q11 q20) q188
   have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q98 q186 q73
   let q196 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q198 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q197 q57
   have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q5 q6) (Tropic.X.NF.atom q11 q5) (Tropic.X.NF.atom q11 q6) q198
   have q200 := Tropic.X.D.good _ true q13 false _ _ q199 (Tropic.Op.minX q11 q5 q2)
   have q201 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q197 q79
   have q202 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q6) (Tropic.X.NF.atom q11 q2) (Tropic.X.NF.atom q11 q6) q201
   have q203 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q83 q197 q73
   have q205 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q85 q53
   let q206 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q196
   let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q196
   let q208 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q53
   have q209 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q85 q206 q208 q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q85 q53) q198 q205
   have q210 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q11 _ q13 _ q25 _ q70 q71) q76
   have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q91 q99 q90
   have q215 := fun (q195 : ¬Tropic.Cmp q11 q32 q13 (Tropic.Op.sub q11 q2 q6)) => have q204 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q202 q195) q203 :); have q212 := (Tropic.X.D.plus _ _ _ _ _ _ q210
     (Tropic.X.D.plus _ _ _ _ _ _ q200 q204 q209) q211 :); have q213 := (Tropic.X.D.doneNeg _ _ _ _ _ q212 (Tropic.X.NF.one q11) q97 :);
     (Tropic.Step.cmp_link q11 q15 (Ej 50) q13 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Step.sign_zero _ _ q127 q213) :)
   have q217 := fun (q194 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q5 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q215) q16 (Tropic.Op.minComp q11 q5 q2 q194)
   have q218 := Tropic.X.D.good _ _ q6 _ _ _ q199 (Classical.byContradiction q217)
   have q219 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53
   let q220 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53
   have q221 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q84 q220
   have q222 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q219 q221
   let q223 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q220
   have q224 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223
   have q225 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q222 q224
   have q226 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q45
   have q227 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q45 q53 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q45 q99 q226
   have q228 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q45
   have q229 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q86 q92 q84 q220 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q45 q45 q98 q227 q228
   have q230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45
   let q231 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45
   have q232 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223 q94 q45 q231 q229 q230
   have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231
   have q234 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q89 q94 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q207 q223) q231 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231) q232 q233
   have q236 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q207
   have q237 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q207 q45 q49 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q207 q186 q236
   have q238 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q207
   have q239 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49 q89 q231 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q207 q207 q74 q237 q238
   have q244 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q27)
   have q249 := fun (q38 : ¬Tropic.Cmp q11 q15 q6 q13) => have q42 := (fun (q40 : Tropic.Cmp q11 q32 q6 q13) => have q41 := (Tropic.Mag.joinOut _ _ _ _ q37 (@Tropic.Mag.forceOut q11 q26 q27 q15 q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16 _ (@Tropic.Mag.weak q11 q26 q27 q32 q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q40 (@Tropic.Step.cmp_z q11 q15 q6 q13 q38) (Tropic.Mag.twoMark q11 q27)) (@Tropic.checked q11 q26 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q41 :) :);
     have q43 := (Tropic.X.D.small _ false _ false q13 _ (Tropic.X.NF.one q11) q42 :); have q185 := (fun (q110 : Tropic.Cmp q11 q32 q6 q23) => have q182 := (Tropic.Step.cmp_link _ _ _ _ q110 (Tropic.Step.cmp_z _ _ _ _ q38) :);
     have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q181 q182 _ (@Tropic.Mag.plus q11 q26 q27 _ (@Tropic.Mag.strong q11 q26 q27 q15 q13 _
     (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16) _ (@Tropic.Mag.weak q11 q26 q27 q32 q6 _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q23 _
     (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) q110 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q11 q27))) (@Tropic.checked q11 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q183) :) :);
     have q191 := (Tropic.X.D.small q11 false q6 true q23 q189 q190 q185 :); have q193 := (Tropic.X.D.negate q11 false q6 q189 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q84 q45) q191 q192 :);
     have q235 := (Tropic.X.D.plus _ _ _ _ _ _ q109 (Tropic.X.D.plus _ _ _ _ _ _ q193 q218 q225) q234 :); have q242 := (fun (q39 : ¬Tropic.Cmp q11 q32 q6 q20) => have q46 := (Tropic.X.D.small q11 false q6 true q20 q45
     (Tropic.X.NF.atom q11 q20) q39 :); have q51 := (Tropic.X.D.plus _ _ _ _ _ _ q43 (Tropic.X.D.negate _ _ _ _ _ q46 q47) q50 :); have q240 := (Tropic.X.D.plus q11 false q6 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q48 q49)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q231) q207 q51 q235 q239 :); have q241 := (Tropic.X.D.doneNeg _ _ _ _ _ q240 (Tropic.X.NF.atom q11 q6) q197 :); (Tropic.Step.cmp_z _ _ _ _ q38 q241 :) :);
     have q243 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q242) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q245 := (Tropic.Mag.weak q11 q26 q27 q15 q20 (Tropic.Pack.spot (Nat.pow 11 10))
     (Tropic.spot_intro q11 q26 10 q20 11 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val z.G q4) rfl) q243 q244 :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 10 q20 11 rfl rfl) (Classical.byContradiction q242) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q11 q27) :);
     have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 6 q6 11 rfl rfl) q38 q16 _ (Tropic.Mag.plus _ _ _ _ q245 _ q246) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q247) :)
   have q250 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q249)
   have q251 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q19) (@Iff.refl _) q250
   have q257 := Tropic.X.G.sub _ _ _ q21 _ (XRTrop.val z.G q4) (XRTrop.val z.G q8) (Tropic.Op.subRow q11 q20 q21)
   have q258 := Tropic.spot_intro q11 q26 0 q13 11 rfl rfl
   have q259 := Tropic.spot_intro q11 q26 5 q22 11 rfl rfl
   have q267 := Tropic.X.D.good _ false q22 true _ _ q62 (Classical.byContradiction q105)
   have q268 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q92 q45
   let q269 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q45 q92
   have q270 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q269
   have q271 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q98 q268 q270
   have q272 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q269
   have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q271 q272
   have q275 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q206
   let q276 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q278 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q277 q275
   have q279 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q6 q18) (Tropic.X.NF.atom q11 q6) (Tropic.X.NF.atom q11 q18) q278
   let q280 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q276
   have q282 := Tropic.X.D.good _ _ q22 _ _ _ q199 (Classical.byContradiction q217)
   have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q280 q53
   have q284 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q280 q206 q208 q53 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q280 q53) q198 q283
   have q285 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q89 q280
   have q286 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q99 q226
   have q287 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q89 q280) q45
   have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q285 q286 q287
   have q290 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q276) q48
   have q291 := Tropic.X.NF.add _ q18 q13 q21 _ _ _ (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q11 q18) (Tropic.X.NF.one q11) q290
   have q292 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q97 q277 q73
   have q293 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q292 q228
   have q294 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q20 q21) (Tropic.X.NF.atom q11 q20) q291 q293
   have q300 := fun (q1 : ¬q4 = q8) => have q256 := (fun (q254 : Tropic.Good q11 false false q22) => q1 (@Iff.mpr _ _ (@RTrop.eq z.G q4 q8) (@Iff.mpr _ _ (Tropic.Op.eqSub q11 q20 q21) q254)) :);
     have q260 := (Tropic.X.G.lower _ _ _ q257 rfl q256 :); have q261 := (Tropic.Mag.weak q11 q26 q27 q15 q13 (Tropic.Pack.spot (Nat.pow 11 0)) q258 q22 (Tropic.Pack.spot (Nat.pow 11 5)) q259 q260 q16 q244 :); have q265 := (fun
     (q253 : Tropic.Cmp q11 q32 q22 q23) => have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q259 _ _ (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) q253 q256 (Tropic.Mag.twoMark q11 q27) :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 7 q23 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q181 (Tropic.Step.cmp_link _ _ _ _ q253 q256) _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q263) :) :); have q266 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q190 q265) q192 :); have q274 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q267 q108) q266 q273 :); have q296 := (fun (q252 : ¬Tropic.Cmp q11 q32 q22 q19) => have q281 := (Tropic.X.D.small q11 false q22 false q19 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q11) q280 q206) q279 q252 :); have q289 := (Tropic.X.D.plus _ _ _ _ _ _ q274 (Tropic.X.D.plus _ _ _ _ _ _ q282 q281 q284) q288 :); have q295 := (@Iff.mpr (q20 = Scale.R.val q8) (Tropic.Good q11 false false q22)
     (Tropic.Op.eqSub q11 q20 q21) (Tropic.X.D.donePos _ _ _ _ q289 q294) :); (q1 (Iff.mpr (@RTrop.eq z.G q4 q8) q295) :) :); have q297 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) q256 :);
     have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 4 q19 11 rfl rfl) _ _ (Tropic.spot_intro q11 q26 0 q13 11 rfl rfl) q251 q297 _ (@Tropic.Mag.plus q11 q26 q27 _ q261 _
     (@Tropic.Mag.weak q11 q26 q27 q32 q22 _ q259 q19 _ (Tropic.spot_intro q11 q26 4 q19 11 rfl rfl) (Classical.byContradiction q296) q256 (Tropic.Mag.twoMark q11 q27))) (@Tropic.checked q11 q26 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q298) :)
   exact Classical.byContradiction q300)

set_option maxHeartbeats 4000000 in
theorem tick_zero : tick z 0 0 = 0 := by
  unfold tick atSix atNine Scale.res'
  rw [hnatCast_zero]; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 : (Hy ℝ) := hnatCast (EjN 6)
                       let q3 := min 0 q2
                       let q4 := Scale.res z.G q3
                       let q5 : (Hy ℝ) := hnatCast (EjN 9)
                       let q6 := min 0 q5
                       let q7 := Scale.res z.G q6
                       have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q9 := q7 / (2 * tier z 9)
                       let q10 := q4 + q9
                       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       let q12 := q10 / (10 * tier z 6)
                       have q13 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                       have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                       let q16 := Ej 9
                       let q17 := Tropic.Step.one q15
                       have q18 := @Iff.mp _ (¬Tropic.Cmp q15 q16 (Ej 50) q17) (@Iff.refl _) q13
                       let q19 := Scale.v z.G
                       have q20 := Tropic.Step.cmp_link q15 q19 (Ej 50) q17 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18)
                       let q21 := Ej 0
                       let q22 := Ej 6
                       let q23 := Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q21 q22) q16) q19
                       have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q23)
                       have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                       let q26 := Scale.R.val q4
                       let q27 := q3 - q26
                       let q28 := q26 + Scale.R.val q9
                       let q29 := Scale.R.val q7
                       let q30 := q6 - q29
                       let q31 : (Tropic.Basis q15) := { base := 7, env := Tropic.fork q15 4 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q17) fun h => q22) (Tropic.fork q15 2 (fun h => Tropic.Step.cost q15 q22) (Tropic.fork q15 3
                                                           (fun h => q16) fun h => Tropic.Step.cost q15 q16))) (Tropic.fork q15 6 (Tropic.fork q15 5 (fun h => Ej 50) fun h => q27) (Tropic.fork q15 7 (fun h => q28) (Tropic.fork q15 8
                         (fun h => q30) fun h => q29))) }
                       have q32 := Tropic.spot_intro q15 q31 2 (Tropic.Step.cost q15 q22) 7 rfl rfl
                       have q33 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                       have q34 := @Iff.mp _ (¬Tropic.Cmp q15 q21 q22 q17) (@Iff.refl _) q33
                       let q35 := Tropic.Step.two q15
                       have q36 := Tropic.Mag.weak q15 q31 q23 q35 q22 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q15 q31 1 q22 7 rfl rfl) (Tropic.Step.cost q15 q22) (Tropic.Pack.spot (Nat.pow 7 2)) q32
                         (Tropic.Step.cost_lb q15 q22) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q15 q23)
                       have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q32 q25) _ q36
                       have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ (@Tropic.spot_intro q15 _ 0 q17 7 rfl rfl))) _ q37
                       have q39 := Tropic.checked q15 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                       have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) _ _ (Tropic.spot_intro q15 q31 1 q22 7 rfl rfl) q34 q20 _ q38 q39
                       have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl)
                       have q42 := Tropic.spot_intro q15 q31 4 (Tropic.Step.cost q15 q16) 7 rfl rfl
                       have q43 := Tropic.Mag.marked _ _ _ _ _ q42 (@Tropic.Mag.rightMark q15 q23 _ q16 q24)
                       have q44 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
                       have q45 := @Iff.mp _ (¬Tropic.Cmp q15 q22 q16 q17) (@Iff.refl _) q44
                       have q46 := Tropic.Mag.weak q15 q31 q23 q35 q16 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q15 q31 3 q16 7 rfl rfl) (Tropic.Step.cost q15 q16) (Tropic.Pack.spot (Nat.pow 7 4)) q42
                         (Tropic.Step.cost_lb q15 q16) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q15 q23)
                       have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q41) _ (Tropic.Mag.plus _ _ _ _ q43 _ q46)
                       have q48 := Tropic.checked q15 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                       have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) _ _ (Tropic.spot_intro q15 q31 3 q16 7 rfl rfl) q45 q20 _ q47 q48
                       have q50 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q49) (@Tropic.Mag.forceOut q15 q31 q23 q16 q17 _ (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) _ _
                         (@Tropic.spot_intro q15 q31 5 _ 7 rfl rfl) q18 q20 _ (@Tropic.Mag.weak q15 q31 q23 q19 _ _ (@Tropic.spot_intro q15 q31 5 _ 7 rfl rfl) q17 _ (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) (@high_size _ qi1)
                         (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rightMark q15 q23 _ q19 (Tropic.Mag.rootMark q15 q23))) (@Tropic.checked q15 q31 _ 7 rfl rfl))
                       let q54 := Tropic.Step.zero q15
                       let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q57 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) _ _ (Tropic.Op.subRow q15 q54 q3) (@Eq.refl (Hy ℝ) q54) (Tropic.X.NF.atom q15 q3) q56
                       let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q62)
                       have q64 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q56 q63
                       have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q2 q3) (Tropic.X.NF.atom q15 q2) (Tropic.X.NF.atom q15 q3) q64
                       have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15))
                       let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q55
                       have q69 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q62) q68 (@Cash.Proof.leaf
                         (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q62) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q56 q66 q67
                       let q71 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q73 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q72 q63
                       have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q2 q22) (Tropic.X.NF.atom q15 q2) (Tropic.X.NF.atom q15 q22) q73
                       have q75 := @Iff.mp _ (Tropic.Good q15 false false (Tropic.Op.sub q15 q2 q22)) (Tropic.Op.eqSub q15 q2 q22) (EjN_cast 6)
                       have q76 := Tropic.X.D.good _ _ q3 _ _ _ q74 (Tropic.Step.of_zero _ _ false q75)
                       have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q78 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q71)
                       have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q71) q68)
                       have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q78 q77 q79
                       let q81 := Q 510000000
                       have q84 := fun (q82 : ¬Tropic.Good q15 true false q81) => @Iff.mp (0 < q81) (¬Tropic.Good q15 true true q81) (Tropic.Op.ltNot q15 q54 q81) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q82)
                       let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q81 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q85
                       have q87 := Tropic.X.D.good q15 true q3 false q81 q86 (Tropic.X.NF.atom q15 q81) (Classical.byContradiction q84)
                       have q88 := @Iff.mp _ (Tropic.Good q15 false false (Tropic.Op.sub q15 q21 q81)) (Tropic.Op.eqSub q15 q21 q81) (And.left (And.right (Ej_trigger 0)))
                       have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q91 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q90)
                       have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q89 q91
                       have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q21 q81) (Tropic.X.NF.atom q15 q21) (Tropic.X.NF.atom q15 q81) q92
                       have q94 := Tropic.X.D.good _ _ q3 _ _ _ q93 (Tropic.Step.of_zero _ _ false q88)
                       have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q90)
                       have q96 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q72 q95
                       have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q21 q22) (Tropic.X.NF.atom q15 q21) (Tropic.X.NF.atom q15 q22) q96
                       have q98 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 q21 q22)) (Tropic.Op.leSub q15 q21 q22) (@And.left _ _ (@Ej_trigger _))
                       have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q72 q99 q67
                       have q101 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q97 q98) q100
                       have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q71)
                       have q103 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q99 q102
                       let q104 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q85
                       have q105 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q71) q104
                       have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q103 q105
                       have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q108 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q107 q102
                       have q109 := Tropic.X.D.plus _ _ _ _ _ _ q87 (Tropic.X.D.plus _ _ _ _ _ _ q94 q101 q106) q108
                       have q110 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q68
                       have q111 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q71) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q71) (@Cash.Proof.z
                         (Hy ℝ) (Tropic.X.NF.setup q15)) q68 q72 q110
                       have q114 := fun (q52 : ¬Tropic.Good q15 true false q3) => have q60 := (fun (q53 : Tropic.Good q15 false false (Tropic.Op.sub q15 q54 q3)) => have q58 := (Tropic.X.D.good _ _ q3 _ _ _ q57
                         (Tropic.Step.of_zero _ _ true q53) :); have q59 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q58 q56) (Tropic.X.NF.atom q15 q3) :); (q52 q59 :) :); have q61 := (Tropic.Step.of_zero _
                         (Tropic.Op.sub q15 q2 q3) true (Tropic.Op.minComp _ _ _ q60) :); have q70 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q65 q61) q69 :); have q112 := (Tropic.X.D.plus _ _ _ _ _ _
                         (Tropic.X.D.plus _ _ _ _ _ _ q70 q76 q80) q109 q111 :); have q113 := (Tropic.X.D.donePos _ _ _ _ q112 (Tropic.X.NF.atom q15 q3) :); (q52 q113 :)
                       have q115 := Tropic.X.D.good _ true q3 false _ _ q57 (Tropic.Op.minX q15 q54 q2)
                       have q116 := Tropic.X.D.doneNeg _ _ _ _ _ q115 (Tropic.X.NF.atom q15 q3) q56
                       have q117 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q114) q116
                       have q118 := fun (q51 : ¬Tropic.Cmp q15 q19 q3 q17) => Tropic.Step.cmp_z _ _ _ _ q51 q117
                       have q119 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q3) (Classical.byContradiction q118)
                       have q120 := @Iff.mp _ (¬Tropic.Cmp q15 q19 q17 q27) (@Iff.refl _) q119
                       have q122 := Tropic.Op.divRow q15 q29 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9)))
                       let q123 := @Tropic.Op.inv q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9)))
                       let q124 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q123 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q125 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q124
                       have q126 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q29 _ _ _ 1 q125
                       have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
                       let q128 := q29 / Scale.R.val (2 * tier z 9)
                       have q129 := Tropic.X.NF.mul _ q29 _ q128 _ _ _ q122 (Tropic.X.NF.atom q15 q29) (Tropic.X.NF.atom q15 q123) q127
                       let q138 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q140 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) _ _ (Tropic.Op.subRow q15 q54 q6) (@Eq.refl (Hy ℝ) q54) (Tropic.X.NF.atom q15 q6) q139
                       let q145 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q145
                       have q147 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) q146
                       have q148 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q139 q147
                       have q149 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q5 q6) (Tropic.X.NF.atom q15 q5) (Tropic.X.NF.atom q15 q6) q148
                       have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q138
                       have q152 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q15) q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q138) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q145) q151
                         (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q150 q139 q67
                       have q154 := Tropic.X.D.good q15 true q6 false q81 q86 (Tropic.X.NF.atom q15 q81) (Classical.byContradiction q84)
                       have q155 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) q151 q86
                       have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q145) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q86 q151)
                       have q157 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q155 q156
                       have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q146
                       have q160 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q16 1 (@Cash.Proof.eps (Hy ℝ)
                         (Tropic.X.NF.setup q15)))) q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (@Cash.Proof.z
                         (Hy ℝ) (Tropic.X.NF.setup q15)) q146 q158 q159
                       have q161 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q5 q16) (Tropic.X.NF.atom q15 q5) (Tropic.X.NF.atom q15 q16) q160
                       have q162 := @Iff.mp _ (Tropic.Good q15 false false (Tropic.Op.sub q15 q5 q16)) (Tropic.Op.eqSub q15 q5 q16) (EjN_cast 9)
                       have q163 := Tropic.X.D.good _ _ q6 _ _ _ q161 (Tropic.Step.of_zero _ _ false q162)
                       have q164 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q158 q91
                       have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q21 q16) (Tropic.X.NF.atom q15 q21) (Tropic.X.NF.atom q15 q16) q164
                       have q166 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 q21 q16)) (Tropic.Op.leSub q15 q21 q16) (@And.left _ _ (@Ej_trigger _))
                       have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q99 q158 q67
                       have q168 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q165 q166) q167
                       have q169 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q90) q146
                       have q170 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q160 q169
                       have q171 := Tropic.X.D.good _ _ q6 _ _ _ q93 (Tropic.Step.of_zero _ _ false q88)
                       have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q146 q104
                       have q173 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q99 q159
                       have q174 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q173 q172
                       have q175 := Tropic.X.D.plus _ _ _ _ _ _ q171 (Tropic.X.D.plus _ _ _ _ _ _ q163 q168 q170) q174
                       have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q177 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q151
                       have q178 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q15) q86 q151 q104 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q151 q107 q177
                       have q179 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q145) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q86 q151) q146 q104 (@Cash.Proof.z
                         (Hy ℝ) (Tropic.X.NF.setup q15)) q151 q151 q176 q178 q177
                       have q182 := fun (q136 : ¬Tropic.Good q15 true false q6) => have q143 := (fun (q137 : Tropic.Good q15 false false (Tropic.Op.sub q15 q54 q6)) => have q141 := (Tropic.X.D.good _ _ q6 _ _ _ q140
                         (Tropic.Step.of_zero _ _ true q137) :); have q142 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q141 q139) (Tropic.X.NF.atom q15 q6) :); (q136 q142 :) :); have q144 := (Tropic.Step.of_zero _
                         (Tropic.Op.sub q15 q5 q6) true (Tropic.Op.minComp _ _ _ q143) :); have q153 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q149 q144) q152 :); have q180 := (Tropic.X.D.plus _ _ _ _ _ _
                         (Tropic.X.D.plus _ _ _ _ _ _ q153 q154 q157) q175 q179 :); have q181 := (Tropic.X.D.donePos _ _ _ _ q180 (Tropic.X.NF.atom q15 q6) :); (q136 q181 :)
                       have q183 := Tropic.X.D.good _ true q6 false _ _ q140 (Tropic.Op.minX q15 q54 q5)
                       have q184 := Tropic.X.D.doneNeg _ _ _ _ _ q183 (Tropic.X.NF.atom q15 q6) q139
                       have q185 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q182) q184
                       have q186 := fun (q135 : ¬Tropic.Cmp q15 q19 q6 q17) => Tropic.Step.cmp_z _ _ _ _ q135 q185
                       have q187 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q186)
                       have q188 := @Iff.mp _ (¬Tropic.Cmp q15 q19 q17 q30) (@Iff.refl _) q187
                       have q190 := Tropic.X.D.good q15 false q29 false q6 q151 (Tropic.X.NF.atom q15 q6) q185
                       let q191 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q192 q177
                       have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q6 q29) (Tropic.X.NF.atom q15 q6) (Tropic.X.NF.atom q15 q29) q193
                       have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q197 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q191) q151 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q191) (@Cash.Proof.leaf
                         (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q138) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q192 q196 q67
                       have q198 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q191)
                       have q199 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q196 q198
                       have q205 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q23)
                       have q210 := fun (q134 : ¬Tropic.Good q15 false false q29) => have q202 := (fun (q189 : ¬Tropic.Cmp q15 q35 q29 q30) => have q195 := (Tropic.X.D.small q15 false q29 true q30 (@Cash.Proof.node (Hy ℝ)
                         (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q191) q151) q194 q189 :); have q200 := (Tropic.X.D.plus _ _ _ _ _ _ q190 (Tropic.X.D.negate _ _ _ _ _ q195 q197) q199 :);
                         have q201 := (Tropic.X.D.donePos _ _ _ _ q200 (Tropic.X.NF.atom q15 q29) :); (q134 q201 :) :); have q203 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q134 :);
                         have q204 := (Tropic.X.G.lower _ _ _ (XRTrop.val z.G q7) rfl q134 :); have q206 := (Tropic.Mag.weak q15 q31 q23 q19 q17 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) q29
                         (Tropic.Pack.spot (Nat.pow 7 9)) (Tropic.spot_intro q15 q31 9 q29 7 rfl rfl) q204 q20 q205 :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q31 9 q29 7 rfl rfl) _ _
                         (Tropic.spot_intro q15 q31 8 q30 7 rfl rfl) (Classical.byContradiction q202) q134 (Tropic.Mag.twoMark q15 q23) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q31 8 q30 7 rfl rfl) _ _
                         (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) q188 q203 _ (Tropic.Mag.plus _ _ _ _ q206 _ q207) (@Tropic.checked q15 q31 _ 7 rfl (@Eq.refl Bool true)) :);
                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q208) :)
                       have q211 := Tropic.Step.prod_left q15 q29 q123 q128 q122 (Classical.byContradiction q210)
                       let q213 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q29 1 q124)
                       have q215 := Tropic.X.D.good q15 false q28 false q3 q68 (Tropic.X.NF.atom q15 q3) q117
                       have q216 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) q68
                       let q217 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
                       have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q219 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q218 q216
                       have q220 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q3 q26) (Tropic.X.NF.atom q15 q3) (Tropic.X.NF.atom q15 q26) q219
                       have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       let q223 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q217
                       have q224 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q15) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q217) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q55) q223 (@Cash.Proof.z
                         (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q222 q218 q67
                       have q225 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q223
                       have q226 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q55) q223 q68 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) q223 q222 q225
                       have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q213 q223
                       have q230 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) q223 q213
                       have q231 := Tropic.X.NF.add q15 q26 q128 q28 q223 q213 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q213 q223) (@Eq.refl (Hy ℝ) q28) (Tropic.X.NF.atom q15 q26) q129 q230
                       let q232 := Scale.R.val q10 / Scale.R.val (10 * tier z 6)
                       have q242 := fun (q1 : ¬q12 = 0) => have q133 := (fun (q131 : Tropic.Good q15 false false q28) => q1 (@Iff.mpr _ _ (@RTrop.eq z.G q12 0) (@Tropic.Step.prod_left q15 q28 _ _ (@Tropic.Op.divRow q15 q28 _) q131)) :);
                         have q212 := (fun (q130 : Tropic.Cmp q15 q35 q28 q128) => Tropic.Step.cmp_link _ _ _ _ q130 q133 q211 :); have q214 := (Tropic.X.D.small q15 false q28 false q128 q213 q129 q212 :); have q235 := (fun
                         (q121 : ¬Tropic.Cmp q15 q35 q28 q27) => have q221 := (Tropic.X.D.small q15 false q28 true q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
                         (⟨0, 1, 0⟩) q217)) q220 q121 :); have q227 := (Tropic.X.D.plus _ _ _ _ _ _ q215 (Tropic.X.D.negate _ _ _ _ _ q221 q224) q226 :); have q229 := (Tropic.X.D.plus q15 false q28 q213 q223 (@Cash.Proof.node (Hy ℝ)
                         (Tropic.X.NF.setup q15) q213 q223) q214 q227 q228 :); have q233 := (Tropic.Step.prod_left q15 q28 (@Tropic.Op.inv q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                         (@Scale.R.val z.G 10) (Scale.R.val (tier z 6)))) q232 (@Tropic.Op.divRow q15 q28 _) (Tropic.X.D.donePos _ _ _ _ q229 q231) :); have q234 := (@Iff.mpr (q12 = 0) (Tropic.Good q15 false false q232)
                         (@RTrop.eq z.G q12 0) q233 :); (q1 q234 :) :); have q236 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q133 :); have q237 := (Tropic.X.G.lower q15 (XRTrop.residue z.G) q28 (XRTrop.val z.G q10)
                         (@Eq.refl Bool true) q133 :); have q238 := (Tropic.Mag.weak q15 q31 q23 q19 q17 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 7 7))
                         (Tropic.spot_intro q15 q31 7 q28 7 rfl rfl) q237 q20 q205 :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q31 7 q28 7 rfl rfl) _ _ (Tropic.spot_intro q15 q31 6 q27 7 rfl rfl)
                         (Classical.byContradiction q235) q133 (Tropic.Mag.twoMark q15 q23) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q31 6 q27 7 rfl rfl) _ _
                         (Tropic.spot_intro q15 q31 0 q17 7 rfl rfl) q120 q236 _ (Tropic.Mag.plus _ _ _ _ q238 _ q239) (@Tropic.checked q15 q31 _ 7 rfl (@Eq.refl Bool true)) :);
                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q240) :)
                       exact Classical.byContradiction q242)

set_option maxHeartbeats 4000000 in
theorem tick_bounds j k : 0 ≤ tick z j k ∧ tick z j k ≤ 1/5 := by
  unfold tick; (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q3 := atNine z k / (2 * tier z 9)
                let q4 := atSix z j + q3
                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                let q6 := q4 / (10 * tier z 6)
                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                let q11 := Ej 9
                let q12 := Tropic.Step.one q10
                have q13 := @Iff.mp _ (¬Tropic.Cmp q10 q11 (Ej 50) q12) (@Iff.refl _) q8
                let q14 := Scale.v z.G
                have q15 := Tropic.Step.cmp_link q10 q14 (Ej 50) q12 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13)
                let q16 := Q 510000000
                let q17 := Tropic.Step.cost q10 q16
                let q18 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9))
                let q19 := Tropic.Op.inv q10 q18
                let q20 := Scale.R.val (atNine z k)
                let q21 := q20 / Scale.R.val (2 * tier z 9)
                let q22 := Ej 6
                let q23 := Scale.R.val (Scale.res z.G q22)
                let q24 := Scale.R.val (Scale.res z.G q11)
                let q25 := Tropic.Op.mul q10 q23 q24
                let q26 := q11 - q24
                let q27 := q22 - q23
                let q28 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q17) fun h => q12) (Tropic.fork q10 2 (fun h => q18) fun h => q19)) (Tropic.fork q10 5
                                                    (Tropic.fork q10 4 (fun h => q20) fun h => q21) (Tropic.fork q10 6 (fun h => q16) fun h => q23))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q24) fun h => q25)
                  (Tropic.fork q10 10 (fun h => q22) fun h => Tropic.Step.cost q10 q22)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q11) fun h => Tropic.Step.cost q10 q11) (Tropic.fork q10 14 (fun h => Ej 50) (Tropic.fork q10 15
                  (fun h => q26) fun h => q27)))) }
                have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl)
                let q30 := Tropic.Step.two q10
                have q31 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q29)
                have q35 := Tropic.spot_intro q10 q28 11 (Tropic.Step.cost q10 q22) 21 rfl rfl
                let q36 := Ej 0
                let q37 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q36 q22) q11) q14
                have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q37)
                have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                have q40 := Tropic.Mag.marked q10 q28 q37 q22 (Tropic.Pack.spot (Nat.pow 21 11)) q35 q39
                have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                have q42 := @Iff.mp _ (¬Tropic.Cmp q10 q36 q22 q12) (@Iff.refl _) q41
                have q43 := Tropic.Mag.weak q10 q28 q37 q30 q22 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q10 q28 10 q22 21 rfl rfl) (Tropic.Step.cost q10 q22) (Tropic.Pack.spot (Nat.pow 21 11)) q35 (Tropic.Step.cost_lb q10 q22)
                  (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q10 q37)
                have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q28 _ _ q29) _ (Tropic.Mag.plus _ _ _ _ q40 _ q43)
                have q45 := Tropic.checked q10 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) 21 rfl rfl
                have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 10 q22 21 rfl rfl) q42 q15 _ q44 q45
                have q47 := Tropic.spot_intro q10 q28 13 (Tropic.Step.cost q10 q11) 21 rfl rfl
                have q48 := Tropic.Mag.marked _ _ _ _ _ q47 (@Tropic.Mag.rightMark q10 q37 _ q11 q38)
                have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
                have q50 := @Iff.mp _ (¬Tropic.Cmp q10 q22 q11 q12) (@Iff.refl _) q49
                have q51 := Tropic.Mag.weak q10 q28 q37 q30 q11 (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q10 q28 12 q11 21 rfl rfl) (Tropic.Step.cost q10 q11) (Tropic.Pack.spot (Nat.pow 21 13)) q47 (Tropic.Step.cost_lb q10 q11)
                  (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q10 q37)
                have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q29) _ (Tropic.Mag.plus _ _ _ _ q48 _ q51)
                have q53 := Tropic.checked q10 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))))) 21 rfl rfl
                have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 12 q11 21 rfl rfl) q50 q15 _ q52 q53
                have q55 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q54) (@Tropic.Mag.forceOut q10 q28 q37 q11 q12 _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 14 _ 21 rfl rfl) q13 q15 _
                  (@Tropic.Mag.weak q10 q28 q37 q14 _ _ (@Tropic.spot_intro q10 q28 14 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.rightMark q10 q37 _ q14
                  (Tropic.Mag.rootMark q10 q37))) (@Tropic.checked q10 q28 _ 21 rfl rfl))
                have q58 := fun (q56 : ¬Tropic.Cmp q10 q14 q11 q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q10 q37 _ q14 q55 (@Tropic.Mag.forceOut q10 q28 q37 q14 q12 _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) q11 _
                  (Tropic.spot_intro q10 q28 12 q11 21 rfl rfl) q56 q15 _ q52 q53))
                have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q58)
                have q60 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q12 q26) (@Iff.refl _) q59
                have q63 := fun (q61 : Tropic.Good q10 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q10 true true q16) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q16) (@And.left _ _ (@Q_large _))
                  (Tropic.Step.of_zero q10 q16 true q61)
                have q65 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q29)
                have q66 := Tropic.Mag.scaleLB _ _ q37 _ _ (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl)
                have q68 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl) (Tropic.Step.cost_lb q10 q16) q63 (Tropic.Mag.rootMark q10 q30)
                have q71 := fun (q69 : Tropic.Good q10 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
                have q73 := @Iff.mp _ (¬Tropic.Cmp q10 q30 q16 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                have q74 := Tropic.checked q10 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) 21 rfl rfl
                have q76 := fun (q67 : Tropic.Cmp q10 q30 q17 q12) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) q67 q71
                  (Tropic.Mag.rootMark q10 q30) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) q73 q15 _
                  (Tropic.Mag.plus _ _ _ _ q68 _ q72) q74 :); (Tropic.Mag.finish _ _ q75 :)
                have q77 := Tropic.Mag.weak q10 q28 q37 q30 q17 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl)
                  (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q10 q37)
                have q82 := fun (q34 : Tropic.Promo q10 true q16 q26) => have q64 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q34) q63 :); have q78 := (Tropic.Mag.weak _ _ _ q30 _ _
                  (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 15 q26 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) q63 (Tropic.Mag.twoMark q10 q37) :); have q79 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ q65 _ q66) _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 15 q26 21 rfl rfl) _ _
                  (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) q60 q64 _ q79 (@Tropic.checked q10 q28 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q80) :)
                let q83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q85
                have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q86
                have q88 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q84 q87
                have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q11 q24) (Tropic.X.NF.atom q10 q11) (Tropic.X.NF.atom q10 q24) q88
                have q90 := Tropic.X.D.lack q10 q16 true q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q86 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q83)) q89 q82
                have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q92 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10))
                have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q91 q84 q92
                have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q85)
                have q97 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q84 q96
                have q99 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q36 q16)) (Tropic.Op.eqSub q10 q36 q16) (And.left (And.right (Ej_trigger 0)))
                have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q101 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q36 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q101)
                have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q100 q102
                have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q36 q16) (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q16) q103
                have q105 := Tropic.X.D.good _ _ q16 _ _ _ q104 (Tropic.Step.of_zero _ _ false q99)
                have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q101)
                have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q106 q107
                have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q36 q11) (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q11) q108
                have q110 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q36 q11)) (Tropic.Op.leSub q10 q36 q11) (@And.left _ _ (@Ej_trigger _))
                have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q106 q111 q92
                have q113 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q109 q110) q112
                have q114 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q111 q87
                let q115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                have q116 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q86 q115
                have q117 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q114 q116
                have q118 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q115
                have q119 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q10) q86 q115 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q85) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q115 q106 q118
                have q123 := fun (q33 : ¬Tropic.Promo q10 true q16 q24) => have q95 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q10 q16 _ q24 _ (Tropic.X.NF.atom q10 q24) q33) q94 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _ q95
                  (Tropic.X.D.negate _ _ _ _ _ q90 q93) q97 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ q98 (Tropic.X.D.plus _ _ _ _ _ _ q105 q113 q117) q119 :); have q121 := (Tropic.X.D.doneNeg _ _ _ _ _ q120
                  (Tropic.X.NF.atom q10 q16) q100 :); (@Iff.mp (0 < q16) (¬Tropic.Good q10 true true q16) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q16) (@And.left _ _ (@Q_large _)) q121 :)
                have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
                have q125 := Tropic.Op.scaleMul q10 2 q24 q18 1 2 rfl (Tropic.Op.castRow q10 2)
                have q126 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q83
                have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q126 rfl
                let q128 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q83
                let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q83
                have q130 := Tropic.X.NF.scale q10 q24 q18 q128 q129 0 2 1 0 rfl q125 (Tropic.X.NF.atom q10 q24) q127
                have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                have q134 := fun (q32 : ¬Tropic.Cmp q10 q30 q24 q18) => have q131 := (Tropic.X.D.small q10 false q24 false q18 q129 q130 q32 :); have q133 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q131 q132)
                  (Tropic.X.NF.atom q10 q24) :); (Tropic.Step.cmp_link _ q30 _ _ q124 q63 q133 :)
                have q135 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) (Tropic.Step.cmp_link _ q30 _ _ q124 q63)
                have q136 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q28 2 q18 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 3 q19 21 rfl rfl) (@Eq.refl (Hy ℝ) q19) q135
                have q137 := Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.ofUnit _ _ q30 _ q136)
                have q143 := fun (q141 : ¬Tropic.Cmp q10 q14 q22 q12) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q10 q37 _ q14 q55 (@Tropic.Mag.forceOut q10 q28 q37 q14 q12 _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) q22 _
                  (Tropic.spot_intro q10 q28 10 q22 21 rfl rfl) q141 q15 _ q44 q45))
                have q144 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q22) (Classical.byContradiction q143)
                have q145 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q12 q27) (@Iff.refl _) q144
                have q149 := fun (q140 : Tropic.Promo q10 true q16 q27) => have q146 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q140) q63 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q10 q28 16 q27 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) q145 q146 _ (@Tropic.Mag.plus q10 q28 q37 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) _ (@Tropic.Mag.plus q10 q28 q37 _ q77 _
                  (@Tropic.Mag.weak q10 q28 q37 q30 q16 _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) q27 _ (Tropic.spot_intro q10 q28 16 q27 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q140) q63 (Tropic.Mag.twoMark q10 q37))))
                  (@Tropic.checked q10 q28 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q147) :)
                let q150 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q152
                have q154 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q153
                have q155 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q151 q154
                have q156 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q22 q23) (Tropic.X.NF.atom q10 q22) (Tropic.X.NF.atom q10 q23) q155
                have q157 := Tropic.X.D.lack q10 q16 true q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q150) q153) q156 q149
                have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q151 q158 q92
                have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q162 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q152)
                have q163 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q151 q162
                have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q166 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q165 q102
                have q167 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q36 q22) (Tropic.X.NF.atom q10 q36) (Tropic.X.NF.atom q10 q22) q166
                have q168 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q36 q22)) (Tropic.Op.leSub q10 q36 q22) (@And.left _ _ (@Ej_trigger _))
                have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q111 q165 q92
                have q170 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q167 q168) q169
                have q171 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q115 q153
                have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q153 q115)
                have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q111 q171 q172
                have q174 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q165 q118
                have q178 := fun (q139 : ¬Tropic.Promo q10 true q16 q23) => have q161 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q10 q16 _ q23 _ (Tropic.X.NF.atom q10 q23) q139) q160 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _ q161
                  (Tropic.X.D.negate _ _ _ _ _ q157 q159) q163 :); have q175 := (Tropic.X.D.plus _ _ _ _ _ _ q164 (Tropic.X.D.plus _ _ _ _ _ _ q105 q170 q173) q174 :); have q176 := (Tropic.X.D.doneNeg _ _ _ _ _ q175
                  (Tropic.X.NF.atom q10 q16) q100 :); (@Iff.mp (0 < q16) (¬Tropic.Good q10 true true q16) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q16) (@And.left _ _ (@Q_large _)) q176 :)
                have q179 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q178)
                have q182 := fun (q180 : ¬Tropic.Good q10 true false q23) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q178) (Tropic.Step.sign_cover _ _ q180)
                have q185 := fun (q183 : ¬Tropic.Good q10 true false q24) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123) (Tropic.Step.sign_cover _ _ q183)
                have q186 := Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (Classical.byContradiction q182) (Classical.byContradiction q185)
                let q187 := Scale.R.val (atSix z j)
                let q188 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q189 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q188
                have q190 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q20 _ _ _ 1 q189
                have q191 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 (@Eq.refl Bool true)
                have q192 := Tropic.X.NF.mul _ q20 _ q21 _ _ _ (Tropic.Op.divRow q10 q20 q18) (Tropic.X.NF.atom q10 q20) (Tropic.X.NF.atom q10 q19) q191
                let q193 := q187 + Scale.R.val q3
                let q194 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q187 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                let q195 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 1 q188
                let q196 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q195
                have q197 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q194 q196
                have q198 := Tropic.X.NF.add q10 q187 q21 q193 q194 q196 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q194 q196) (@Eq.refl (Hy ℝ) q193) (Tropic.X.NF.atom q10 q187) q192 q197
                let q199 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 10) (Scale.R.val (tier z 6))
                let q200 := Tropic.Op.inv q10 q199
                let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q200 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q202 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q201
                have q203 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q19 _ _ _ 1 q202
                have q204 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q20 _ _ _ 1 q203
                have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 (@Eq.refl Bool true)
                have q206 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q187 _ _ _ 1 q202
                have q207 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q206 (@Eq.refl Bool true)
                let q208 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q187 1 q201)
                let q209 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q19 1 q201))
                have q210 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q208 q209
                have q211 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q207 q205 q210
                let q212 := Scale.R.val q4 / Scale.R.val (10 * tier z 6)
                have q213 := Tropic.X.NF.mul _ q193 _ q212 _ _ _ (@Tropic.Op.divRow q10 _ _) q198 (@Tropic.X.NF.atom q10 _) q211
                let q214 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (@Scale.R.val z.G 5)
                have q215 := Tropic.Op.scaleMul _ _ _ q214 _ _ (Tropic.Op.divRow q10 q12 5) (Tropic.Op.oneRow q10)
                have q216 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 5)
                have q217 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) q217 rfl
                let q219 := Tropic.Op.inv q10 5
                let q220 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q221 := Tropic.X.NF.scale q10 q12 q219 q220 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) 4 1 0 4 rfl q216 (Tropic.X.NF.one q10) q218
                have q222 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) q217 rfl
                have q223 := Tropic.X.NF.scale q10 q219 q214 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 4⟩)
                  (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) 0 1 0 0 rfl q215 q221 q222
                have q224 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                have q225 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q209
                have q226 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q209 (@Cash.Proof.leaf (Hy ℝ)
                  (Tropic.X.NF.setup q10) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q209 q224 q225
                have q227 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q209 q208
                have q228 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 4⟩) (@Cash.Proof.eps (Hy ℝ)
                  (Tropic.X.NF.setup q10))) q209) q208 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q209 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q209 q208) q226 q227
                have q229 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q212 q214) q213 q223 q228
                have q230 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q150
                have q231 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q230
                have q232 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                let q233 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q150
                let q234 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 q150
                have q235 := Tropic.X.NF.mul q10 q23 q24 q25 q233 q128 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q234) (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q10 q23) (Tropic.X.NF.atom q10 q24) q232
                have q236 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q234
                have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 4⟩) (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) q236 (@Eq.refl Bool true)
                have q238 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q201
                have q239 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q23 q201 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) q201 1 q238
                let q240 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q23 1 q201
                have q241 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q10) q19 q201 q150 q240 1 q239
                have q242 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q241
                have q243 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q20 _ _ _ 1 q242
                have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
                let q245 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 4⟩) q234
                let q246 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q19 1 q240))
                let q247 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q246
                have q248 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q245 q247
                have q249 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q237 q244 q248
                have q250 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q239
                have q251 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q10) q187 q201 q234 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 q240) 1 q250
                have q252 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q251 (@Eq.refl Bool true)
                let q253 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q187 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 q240)
                have q254 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q245 q247) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q253)
                have q255 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q249 q252 q254
                have q257 := Tropic.X.D.good q10 true q193 false q187 q194 (Tropic.X.NF.atom q10 q187) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ (@atSix_bounds z qi1 j)))
                have q258 := Tropic.X.D.good q10 true q18 false q24 q128 (Tropic.X.NF.atom q10 q24) (Classical.byContradiction q185)
                have q259 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q258 q127) q130
                have q260 := Iff.mpr (Tropic.Step.inv_good q10 q18 q19 rfl true false) q259
                have q261 := Tropic.Step.prod_sign q10 q20 q19 q21 (Tropic.Op.divRow q10 q20 q18) false false (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ (@atNine_bounds z qi1 k))) q260
                have q262 := Tropic.X.D.good q10 true q193 false q21 q196 q192 q261
                have q263 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q257 q262 q197) q198
                have q264 := Tropic.Step.inv_good q10 q199 q200 rfl true false
                have q265 := Tropic.X.D.good q10 true q199 false q23 q233 (Tropic.X.NF.atom q10 q23) (Classical.byContradiction q182)
                have q266 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q150
                have q267 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q266 rfl
                have q268 := Tropic.Op.scaleMul q10 10 q23 q199 1 10 rfl (Tropic.Op.castRow q10 10)
                let q269 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨10, 0, 0⟩) q150
                have q270 := Tropic.X.NF.scale q10 q23 q199 q233 q269 0 10 9 0 rfl q268 (Tropic.X.NF.atom q10 q23) q267
                have q271 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q265 q267) q270
                have q272 := Tropic.Step.prod_sign q10 q193 q200 q212 (Tropic.Op.divRow q10 q193 q199) false false q263 (Iff.mpr q264 q271)
                have q273 := @Iff.mpr _ (Tropic.Good q10 true false q212) (@RTrop.le z.G 0 q6) q272
                have q278 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q253
                have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q278 (@Eq.refl Bool true)
                have q280 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨0, 1, 4⟩) (⟨0, 2, 0⟩) q236 rfl
                have q281 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q246
                have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q281 (@Eq.refl Bool true)
                let q283 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q234
                let q284 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨10, 0, 0⟩) q246
                have q285 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q283 q284
                have q286 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q280 q282 q285
                let q287 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨10, 0, 0⟩) q253
                have q288 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q287 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q283 q284)
                have q289 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q279 q286 q288
                have q290 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q266
                have q291 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q290 rfl
                have q292 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q83
                have q293 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q187 _ _ _ 1 q292
                have q294 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q293 rfl
                let q295 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q234
                let q296 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q187 1 q83
                let q297 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q296
                have q298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q295 q297
                have q299 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q291 q294 q298
                let q300 := Tropic.Op.sub q10 q187 q23
                let q301 := Tropic.Op.mul q10 q24 q300
                have q302 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q194
                have q303 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q151 q302
                have q304 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q187 q23) (Tropic.X.NF.atom q10 q187) (Tropic.X.NF.atom q10 q23) q303
                have q305 := Tropic.X.NF.mul _ q24 _ q301 _ _ _ (@Eq.refl (Hy ℝ) q301) (Tropic.X.NF.atom q10 q24) q304 q299
                have q306 := @Iff.mp (q187 ≤ Scale.R.val (tier z 6)) (Tropic.Good q10 true true q300) (Tropic.Op.leSub q10 q187 q23) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ (@atSix_bounds z qi1 j)))
                have q307 := Tropic.Step.prod_sign _ _ _ q301 rfl _ _ (Classical.byContradiction q185) q306
                have q308 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q234 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q296 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q310 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q296
                have q311 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) q295 q297 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q234) q310 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q308 q309 q92
                have q312 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 true _ _ q305 q307) q311
                have q313 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q234 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q314 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q295 q310
                let q315 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q295 q310
                have q316 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q234) q310 q283 q295 q315 q313 q314
                have q317 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q315 q284
                have q318 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q316 q317
                let q319 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q315 q284
                have q320 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q287 q319
                have q321 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q318 q320
                let q323 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
                have q324 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q323
                have q325 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q324 rfl
                let q326 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q323
                let q328 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q323
                have q329 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q328 q287
                have q330 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q328 q287) q319
                have q331 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q329 q330
                let q333 := Tropic.Op.mul q10 q18 q19
                have q334 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q189
                have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q334 (@Eq.refl Bool true)
                have q336 := Tropic.X.NF.mul _ q18 _ q333 _ _ _ (@Eq.refl (Hy ℝ) q333) q130 (Tropic.X.NF.atom q10 q19) q335
                have q337 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q338 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 q188
                let q339 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q338
                have q340 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q339
                have q341 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q337 q340
                have q342 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q333 q12) q336 (Tropic.X.NF.one q10) q341
                have q343 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q324 rfl
                have q344 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q338
                have q345 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q20 q338 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) q338 1 q344
                have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q345 (@Eq.refl Bool true)
                let q347 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 1 q338
                have q348 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q323) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q347)
                have q349 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q343 q346 q348
                let q350 := Tropic.Op.sub q10 q333 q12
                have q351 := Tropic.Step.of_zero _ (Tropic.Op.mul q10 q350 q326) true (Tropic.X.clearEq q10 q18 q19 q326 rfl q135)
                have q352 := Tropic.X.D.good _ _ q25 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q342 rfl q349) q351
                have q353 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q324 rfl
                have q354 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q347
                have q355 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q354 (@Eq.refl Bool true)
                let q356 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q323
                let q357 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q347
                have q358 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q356 q357
                have q359 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q353 q355 q358
                let q360 := Tropic.Op.mul q10 q199 q200
                have q361 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q23 _ _ _ 1 q202
                have q362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q361 (@Eq.refl Bool true)
                have q363 := Tropic.X.NF.mul _ q199 _ q360 _ _ _ (@Eq.refl (Hy ℝ) q360) q270 (Tropic.X.NF.atom q10 q200) q362
                have q364 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨10, 0, 0⟩) q240)
                have q365 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q337 q364
                have q366 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q360 q12) q363 (Tropic.X.NF.one q10) q365
                have q367 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q296
                have q368 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q367 (@Eq.refl Bool true)
                have q369 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q240
                have q370 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q24 q240 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) q240 1 q369
                have q371 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q187 q240 q83 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q24 1 q240) 1 q370
                have q372 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q371 (@Eq.refl Bool true)
                have q373 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q310 q287
                have q374 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
                  (⟨10, 0, 0⟩) q240) q297 q310 q287 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q287 q310) q368 q372 q373
                have q377 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
                have q381 := fun (q375 : ¬Tropic.Cmp q10 q30 q23 q199) => have q376 := (Tropic.X.D.small q10 false q23 false q199 q269 q270 q375 :); have q378 := (Tropic.X.D.scale q10 false q23 false 1 9 q269 q233 q376 q377 :);
                  have q379 := (Tropic.X.D.donePos q10 false q23 q233 q378 (Tropic.X.NF.atom q10 q23) :); (Tropic.Step.cmp_link q10 q30 q16 q23 q179 q63 q379 :)
                have q382 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q381) (Tropic.Step.cmp_link _ q30 _ _ q179 q63)
                let q383 := Tropic.Op.sub q10 q360 q12
                have q384 := Tropic.Step.of_zero _ (Tropic.Op.mul q10 q383 q297) true (Tropic.X.clearEq q10 q199 q200 q297 rfl q382)
                have q385 := Tropic.X.D.good _ _ q25 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q366 rfl q374) q384
                have q386 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q253 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                have q387 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q296 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q388 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 10, 0⟩) q253
                have q389 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) q287 q310 q388 q297 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q10)) q386 q387 q92
                have q390 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q354 rfl
                have q391 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q19 _ _ _ 1 q369
                have q392 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q24 q240 q188 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q19 1 q240) 1 q391
                have q393 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q20 _ _ _ 1 q392
                have q394 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q393 (@Eq.refl Bool true)
                have q395 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q357 q284
                let q396 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q347
                have q397 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
                  (⟨10, 0, 0⟩) q240) q396 q357 q284 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q357 q284) q390 q394 q395
                have q398 := Tropic.Step.of_zero _ (Tropic.Op.mul q10 q383 q396) true (Tropic.X.clearEq q10 q199 q200 q396 rfl q382)
                have q399 := Tropic.X.D.good _ _ q25 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q366 rfl q397) q398
                have q400 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q347 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q401 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q246 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                let q402 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 10, 0⟩) q246
                have q403 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) q357 q284 q396 q402 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q10)) q400 q401 q92
                have q404 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q388 q396
                have q405 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q297 q402
                let q406 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q297 q402
                have q407 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q388 q396) q406
                have q408 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q404 q405 q407
                have q409 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q385 q389) (Tropic.X.D.negate _ _ _ _ _ q399 q403) q408
                have q410 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q388
                have q411 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q10) q388 q396 q357 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q388 q400 q410
                have q412 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q356 q388
                have q413 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q10) q356 q357 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q388 q396) q388 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q356 q388) q411 q412
                have q414 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q356 q388) q406
                have q415 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q413 q414
                have q416 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q352 q359) q409 q415
                have q417 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q323 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                have q418 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q417 q386 q92
                have q419 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q295
                have q420 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q10) q295 q310 q297 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q295 q387 q419
                have q421 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) q315 q284 q297 q402 q295 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q295 q420 q401 q419
                have q422 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q295
                have q423 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q328 q287) q319 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q356 q388) q406 (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q10)) q295 q295 q418 q421 q422
                have q427 := Tropic.Step.prod_nz q10 q23 q24 q25 rfl (Tropic.Step.cmp_link _ q30 _ _ q179 q63) (Tropic.Step.cmp_link _ q30 _ _ q124 q63)
                have q431 := fun (q429 : Tropic.Good q10 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) (Tropic.Step.cmp_link _ q30 _ _ q124 q63) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q18 q19 (@Eq.refl
                  (Hy ℝ) q19) _ _) q429)
                have q435 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.rootMark q10 q30)
                have q437 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q28 7 q23 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q24 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 9 q25 21 rfl rfl) (@Eq.refl (Hy ℝ) q25) q427
                have q438 := Tropic.Mag.negUnit q10 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) q437
                have q443 := fun (q439 : ¬Tropic.Cmp q10 q30 q18 q24) => have q440 := (Tropic.X.D.small q10 false q18 false q24 q128 (Tropic.X.NF.atom q10 q24) q439 :);
                  have q441 := (Tropic.X.D.scale q10 false q18 false 2 0 q128 q129 q440 q127 :);
                  (Tropic.Step.cmp_link q10 q30 q24 q18 (Classical.byContradiction q134) (Tropic.Step.cmp_link _ q30 _ _ q124 q63) (Tropic.X.D.donePos q10 false q18 q129 q441 q130) :)
                have q444 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 2 q18 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q24 21 rfl rfl) (Classical.byContradiction q443) q135 (Tropic.Mag.rootMark q10 q30)
                have q445 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q438) _ q444
                have q446 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 7 q23 21 rfl rfl) q179 q63 (Tropic.Mag.rootMark q10 q30)
                have q451 := fun (q449 : Tropic.Good q10 false false q200) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q381) (Tropic.Step.cmp_link _ q30 _ _ q179 q63) (@Iff.mp _ _
                  (@Tropic.Step.inv_good q10 q199 q200 rfl _ _) q449)
                have q453 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q217 rfl
                have q454 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q188
                have q455 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q10) q20 q188 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) q188 1 q454
                have q456 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q455 (@Eq.refl Bool true)
                have q457 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q24 _ _ _ 1 q454
                have q458 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q457 (@Eq.refl Bool true)
                let q459 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q338
                have q460 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q196 q459
                have q461 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q456 q458 q460
                let q462 := Tropic.Op.sub q10 q20 q24
                have q463 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q326
                have q464 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q10) q326 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q83) q128 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q326 q84 q463
                have q465 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q20 q24) (Tropic.X.NF.atom q10 q20) (Tropic.X.NF.atom q10 q24) q464
                have q466 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q10 q19 q462)) (Tropic.X.NF.atom q10 q19) q465 q461
                have q467 := @Iff.mp (q20 ≤ Scale.R.val (tier z 9)) (Tropic.Good q10 true true q462) (Tropic.Op.leSub q10 q20 q24) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ (@atNine_bounds z qi1 k)))
                have q468 := Tropic.X.D.good _ _ q21 true _ _ q466 (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q260 q467)
                have q469 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q470 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q471 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q195
                have q472 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q10) q459 q196 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q338) q471 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ)
                  (Tropic.X.NF.setup q10)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q469 q470 q92
                let q473 := Tropic.Op.mul q10 q350 q220
                have q474 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q217 rfl
                have q475 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q344 rfl
                have q476 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q339
                have q477 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q339 q220 (@Cash.Proof.leaf (Hy ℝ)
                  (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q339 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps
                  (Hy ℝ) (Tropic.X.NF.setup q10))) q339) q474 q475 q476
                have q478 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q473) q342 (@Eq.refl (Hy ℝ) q220) q477
                have q479 := Tropic.Step.of_zero _ q473 true (Tropic.X.clearEq q10 q18 q19 q220 rfl q135)
                have q480 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q217 rfl
                have q481 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q338
                have q482 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q481 (@Eq.refl Bool true)
                have q483 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q459
                have q484 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q339 (@Cash.Proof.leaf (Hy ℝ)
                  (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q459 (@Cash.Proof.node
                  (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q459) q480 q482 q483
                have q485 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q478 q479) q484
                have q486 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q471
                have q487 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q488 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
                have q489 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q459 (@Cash.Proof.leaf (Hy ℝ)
                  (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q338) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q487 q488
                have q490 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q489 q486
                have q491 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q468 q472) q485 q490
                have q492 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                have q493 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q471
                have q494 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q471 (@Cash.Proof.leaf (Hy ℝ)
                  (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q471 q492 q493
                have q496 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q507 := Tropic.checked q10 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) 21 rfl rfl
                have q509 := fun (q1 : ¬(0 ≤ q6 ∧ q6 ≤ 1 / 5)) => have q275 := (fun (q256 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q212 q214)) => have q274 := (Iff.mpr (@RTrop.le z.G q6 (1 / 5)) (@Iff.mpr _ _
                  (@Tropic.Op.leSub q10 q212 q214) (@Tropic.Step.sign_cover q10 _ q256)) :); (q1 (And.intro q273 q274) :) :); have q276 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Classical.byContradiction q275) q186 :);
                  have q277 := (Tropic.X.D.good _ _ q25 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q229 q235 q255) q276 :); have q322 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q277 q289) q312 q321 :);
                  have q426 := (fun (q138 : ¬Tropic.Cmp q10 q30 q25 q20) => have q327 := (Tropic.X.D.small q10 true q25 true q20 q326 (Tropic.X.NF.atom q10 q20) q138 :); have q332 := (Tropic.X.D.plus _ _ _ _ _ _
                  (Tropic.X.D.scale _ _ _ _ _ _ _ _ q327 q325) q322 q331 :); have q424 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q332 q416 q423) q235 q308 :); (Tropic.Step.prod_nz q10 q23 q24 q25 (@Eq.refl (Hy ℝ) q25)
                  (Tropic.Step.cmp_link _ q30 _ _ q179 q63) (Tropic.Step.cmp_link _ q30 _ _ q124 q63) (Tropic.Step.sign_zero _ _ q186 q424) :) :); have q428 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q426) q427 :);
                  have q432 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q10 q20 q18) q428 q431 :); have q433 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q28 4 q20 21 rfl rfl) _ _
                  (Tropic.spot_intro q10 q28 3 q19 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 5 q21 21 rfl rfl) (Tropic.Op.divRow q10 q20 q18) q432 :); have q434 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q433) :);
                  have q436 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.plus _ _ _ _ q434 _ q435) :); have q447 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 9 q25 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 4 q20 21 rfl rfl)
                  (Classical.byContradiction q426) q427 (Tropic.Mag.rootMark q10 q30) :); have q500 := (fun (q448 : ¬Tropic.Cmp q10 q30 q21 q12) => have q452 := (Tropic.X.D.small _ true _ true q12 _ (Tropic.X.NF.one q10) q448 :);
                  have q495 := (Tropic.X.D.plus q10 true q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf
                  (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) q471) q471 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q452 q453) q491 q494 :);
                  have q497 := (Tropic.X.D.doneNeg q10 true q21 q471 q196 q495 q192 q496 :); have q498 := (Tropic.Step.prod_sign _ _ _ (Tropic.Op.mul q10 q21 q200) rfl _ _ q497 (Iff.mpr q264 q271) :); have q499 := (Tropic.Step.sign_zero _ _
                  (@Tropic.Step.prod_sign q10 q21 q200 _ rfl _ _ q261 (Iff.mpr q264 q271)) q498 :); (Tropic.Step.prod_nz _ q21 _ _ rfl q432 q451 q499 :) :); have q501 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q10 q28 5 q21 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) (Classical.byContradiction q500) q432 (Tropic.Mag.rootMark q10 q30) :); have q502 := (Tropic.Mag.plus _ _ _ _ q446 _
                  (Tropic.Mag.plus _ _ _ _ q447 _ q501) :); have q503 := (Tropic.Mag.plus _ _ _ _ q436 _ (Tropic.Mag.plus _ _ _ _ q445 _ q502) :); have q504 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 0 _ 21 rfl rfl) _ q503
                  (@Tropic.checked q10 q28 _ 21 rfl (@Eq.refl Bool true)) :); have q505 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q17 21 rfl rfl) q504 :); have q506 := (Tropic.Mag.plus _ _ _ _
                  (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 1 q12 21 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q505 _ q68) :); have q508 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q10 q28 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q28 6 q16 21 rfl rfl) q73 q15 _ q506 q507 :); (Tropic.Mag.finish _ _ q508 :)
                exact Classical.byContradiction q509)

set_option maxHeartbeats 4000000 in
theorem late k : 1/10 ≤ tick z (EjN 6) k := by
  unfold tick
  rw [show atSix z (EjN 6) = tier z 6 by unfold atSix Scale.res'; rw [min_self]; rfl]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q3 : (Scale.R z.G) := 1 / 10
   let q4 := tier z 6
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := atNine z k / (2 * tier z 9)
   let q7 := q4 + q6
   let q8 := q7 / (10 * q4)
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Ej 9
   let q13 := Tropic.Step.one q11
   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Ej 50) q13) (@Iff.refl _) q9
   let q15 := Scale.v z.G
   have q16 := Tropic.Step.cmp_link q11 q15 (Ej 50) q13 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q17 := Ej 0
   let q18 := Ej 6
   let q19 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q17 q18) q12) q15
   have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q19)
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
   let q22 := Scale.R.val (Scale.res z.G q18)
   let q23 := q18 - q22
   let q24 := Q 510000000
   let q25 := Tropic.Step.cost q11 q24
   let q26 := Scale.R.val (Scale.res z.G q12)
   let q27 := q12 - q26
   let q28 : (Tropic.Basis q11) := { base := 9, env := Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q18) (Tropic.fork q11 2 (fun h => Tropic.Step.cost q11 q18) (Tropic.fork q11 3 (fun h => q12) fun h =>
                                       Tropic.Step.cost q11 q12))) (Tropic.fork q11 6 (Tropic.fork q11 5 (fun h => Ej 50) fun h => q23) (Tropic.fork q11 7 (fun h => q25) (Tropic.fork q11 8 (fun h => q24) fun h => q27))) }
   have q29 := Tropic.spot_intro q11 q28 2 (Tropic.Step.cost q11 q18) 9 rfl rfl
   have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q18 q13) (@Iff.refl _) q30
   let q32 := Tropic.Step.two q11
   have q33 := Tropic.Mag.weak q11 q28 q19 q32 q18 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q11 q28 1 q18 9 rfl rfl) (Tropic.Step.cost q11 q18) (Tropic.Pack.spot (Nat.pow 9 2)) q29 (Tropic.Step.cost_lb q11 q18)
     (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q11 q19)
   have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q29 q21) _ q33
   have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q13 9 rfl rfl))) _ q34
   have q36 := Tropic.checked q11 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 1 q18 9 rfl rfl) q31 q16 _ q35 q36
   have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl)
   have q39 := Tropic.spot_intro q11 q28 4 (Tropic.Step.cost q11 q12) 9 rfl rfl
   have q40 := Tropic.Mag.marked _ _ _ _ _ q39 (@Tropic.Mag.rightMark q11 q19 _ q12 q20)
   have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q12 q13) (@Iff.refl _) q41
   have q43 := Tropic.Mag.weak q11 q28 q19 q32 q12 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q11 q28 3 q12 9 rfl rfl) (Tropic.Step.cost q11 q12) (Tropic.Pack.spot (Nat.pow 9 4)) q39 (Tropic.Step.cost_lb q11 q12)
     (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q11 q19)
   have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q38) _ (Tropic.Mag.plus _ _ _ _ q40 _ q43)
   have q45 := Tropic.checked q11 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
   have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 3 q12 9 rfl rfl) q42 q16 _ q44 q45
   have q47 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q46) (@Tropic.Mag.forceOut q11 q28 q19 q12 q13 _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) _ _ (@Tropic.spot_intro q11 q28 5 _ 9 rfl rfl) q14 q16 _
     (@Tropic.Mag.weak q11 q28 q19 q15 _ _ (@Tropic.spot_intro q11 q28 5 _ 9 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q11 q19 _ q15
     (Tropic.Mag.rootMark q11 q19))) (@Tropic.checked q11 q28 _ 9 rfl rfl))
   have q50 := fun (q48 : ¬Tropic.Cmp q11 q15 q18 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q11 q19 _ q15 q47 (@Tropic.Mag.forceOut q11 q28 q19 q15 q13 _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) q18 _
     (Tropic.spot_intro q11 q28 1 q18 9 rfl rfl) q48 q16 _ q35 q36))
   have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q18) (Classical.byContradiction q50)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q23) (@Iff.refl _) q51
   let q56 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 10) (Scale.R.val q4)
   let q57 := Scale.R.val (atNine z k)
   let q58 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9))
   let q59 := Tropic.Op.inv q11 q58
   let q60 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q59 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q61 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q60
   have q62 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 1 q61
   have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
   let q64 := q57 / Scale.R.val (2 * tier z 9)
   have q65 := Tropic.X.NF.mul _ q57 _ q64 _ _ _ (Tropic.Op.divRow q11 q57 q58) (Tropic.X.NF.atom q11 q57) (Tropic.X.NF.atom q11 q59) q63
   let q66 := Tropic.Op.inv q11 q56
   let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q66 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q68 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q67
   have q69 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q59 _ _ _ 1 q68
   have q70 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q57 _ _ _ 1 q69
   have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
   let q72 := Tropic.Op.mul q11 q64 q66
   have q73 := Tropic.X.NF.mul _ q64 _ q72 _ _ _ rfl q65 (@Tropic.X.NF.atom q11 _) q71
   have q79 := fun (q77 : ¬Tropic.Cmp q11 q15 q12 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q11 q19 _ q15 q47 (@Tropic.Mag.forceOut q11 q28 q19 q15 q13 _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) q12 _
     (Tropic.spot_intro q11 q28 3 q12 9 rfl rfl) q77 q16 _ q44 q45))
   have q80 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q79)
   have q81 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q13 q27) (@Iff.refl _) q80
   have q84 := fun (q82 : Tropic.Good q11 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q11 true true q24) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q24 true q82)
   have q86 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q87 := Tropic.Mag.scaleLB q11 q28 q19 q24 (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.spot_intro q11 q28 7 q25 9 rfl rfl)
   have q88 := Tropic.Mag.plus q11 q28 q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q86 (Tropic.Pack.spot (Nat.pow 9 7)) q87
   have q90 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q11 q28 8 q24 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 7 q25 9 rfl rfl) (Tropic.Step.cost_lb q11 q24) q84 (Tropic.Mag.rootMark q11 q32)
   have q93 := fun (q91 : Tropic.Good q11 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
   have q95 := @Iff.mp _ (¬Tropic.Cmp q11 q32 q24 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q96 := Tropic.checked q11 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7)))))) 9 rfl rfl
   have q98 := fun (q89 : Tropic.Cmp q11 q32 q25 q13) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 7 q25 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) q89 q93 (Tropic.Mag.rootMark q11 q32) :);
     have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 8 q24 9 rfl rfl) q95 q16 _ (Tropic.Mag.plus _ _ _ _ q90 _ q94) q96 :); (Tropic.Mag.finish _ _ q97 :)
   have q99 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q11 q28 7 q25 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 8 q24 9 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q93 (Tropic.Mag.twoMark q11 q19)
   have q104 := fun (q76 : Tropic.Promo q11 true q24 q27) => have q85 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q84 :); have q100 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q11 q28 8 q24 9 rfl rfl) _ _
     (Tropic.spot_intro q11 q28 9 q27 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q84 (Tropic.Mag.twoMark q11 q19) :); have q101 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) :);
     have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 9 q27 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) q81 q85 _ q101 (@Tropic.checked q11 q28 _ 9 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q102) :)
   let q105 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q107 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q107
   have q109 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q108
   have q110 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q106 q109
   have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q12 q26) (Tropic.X.NF.atom q11 q12) (Tropic.X.NF.atom q11 q26) q110
   have q112 := Tropic.X.D.lack q11 q24 true q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q108 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q105)) q111 q104
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q113 q106 q114
   have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107)
   have q119 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q106 q118
   have q121 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q17 q24)) (Tropic.Op.eqSub q11 q17 q24) (And.left (And.right (Ej_trigger 0)))
   have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q123 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q17 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q124 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q123)
   have q125 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q122 q124
   have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q17 q24) (Tropic.X.NF.atom q11 q17) (Tropic.X.NF.atom q11 q24) q125
   have q127 := Tropic.X.D.good _ _ q24 _ _ _ q126 (Tropic.Step.of_zero _ _ false q121)
   have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q128 q124
   have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q17 q12) (Tropic.X.NF.atom q11 q17) (Tropic.X.NF.atom q11 q12) q129
   have q131 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q17 q12)) (Tropic.Op.leSub q11 q17 q12) (@And.left _ _ (@Ej_trigger _))
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q128 q132 q114
   have q134 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q130 q131) q133
   let q135 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q136 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q135 q108
   have q137 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q108 q135)
   have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q136 q132 q137
   have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q135
   have q140 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q11) q108 q135 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q107) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q135 q128 q139
   have q144 := fun (q75 : ¬Tropic.Promo q11 true q24 q26) => have q117 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q11 q24 _ q26 _ (Tropic.X.NF.atom q11 q26) q75) q116 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ q117
     (Tropic.X.D.negate _ _ _ _ _ q112 q115) q119 :); have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q120 (Tropic.X.D.plus _ _ _ _ _ _ q127 q134 q138) q140 :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ q141 (Tropic.X.NF.atom q11 q24) q122 :);
     (@Iff.mp (0 < q24) (¬Tropic.Good q11 true true q24) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q24) (@And.left _ _ (@Q_large _)) q142 :)
   have q146 := fun (q74 : ¬Tropic.Good q11 true false q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.sign_cover _ _ q74)
   have q147 := Tropic.X.D.good q11 true q58 false q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q105) (Tropic.X.NF.atom q11 q26) (Classical.byContradiction q146)
   have q148 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q105
   have q149 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q148 rfl
   have q150 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q147 q149) (@Tropic.X.NF.scale q11 q26 q58 _ _ 0 2 1 0 (@Eq.refl Bool true) (@Tropic.Op.scaleMul q11 _ q26 q58 1 2 rfl (@Tropic.Op.castRow q11 2))
     (Tropic.X.NF.atom q11 q26) q149)
   have q151 := Iff.mpr (Tropic.Step.inv_good q11 q58 q59 rfl true false) q150
   have q152 := Tropic.Step.prod_sign q11 q57 q59 q64 (Tropic.Op.divRow q11 q57 q58) false false (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ (@atNine_bounds z qi1 k))) q151
   let q154 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (@Scale.R.val z.G 10)
   let q155 := Scale.R.val q7 / Scale.R.val (10 * q4)
   let q156 := Tropic.Op.sub q11 q154 q155
   let q157 := Tropic.Op.mul q11 q56 q66
   have q158 := Tropic.Op.scaleMul q11 10 q22 q56 1 10 rfl (Tropic.Op.castRow q11 10)
   let q159 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q160 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q159
   have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q160 (@Eq.refl Bool true)
   let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q159
   let q163 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨10, 0, 0⟩) q159
   have q164 := Tropic.X.NF.scale q11 q22 q56 q162 q163 0 10 9 0 (@Eq.refl Bool true) q158 (Tropic.X.NF.atom q11 q22) q161
   have q165 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q22 _ _ _ 1 q68
   have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q165 (@Eq.refl Bool true)
   have q167 := Tropic.X.NF.mul _ q56 _ q157 _ _ _ (@Eq.refl (Hy ℝ) q157) q164 (Tropic.X.NF.atom q11 q66) q166
   have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q169 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q22 1 q67
   let q170 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨10, 0, 0⟩) q169
   have q171 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q170
   have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q168 q171
   have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q157 q13) q167 (Tropic.X.NF.one q11) q172
   let q174 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q175 := Tropic.Op.mul q11 (Tropic.Op.sub q11 q157 q13) q174
   have q176 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q176 rfl
   have q178 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q11) q169
   have q179 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q178 (@Eq.refl Bool true)
   have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q170
   have q181 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q170 q174 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q170 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11))) q170) q177 q179 q180
   have q182 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q175) q173 (@Eq.refl (Hy ℝ) q174) q181
   have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   have q192 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q176 rfl
   have q193 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q169
   have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q193 (@Eq.refl Bool true)
   let q195 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q169
   have q196 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 9⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q195
   have q197 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q192 q194 q196
   let q199 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q59 1 q67)
   let q200 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q199
   have q201 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q200 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 9⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q195)
   have q203 := Tropic.Op.scaleMul _ _ _ q154 _ _ (Tropic.Op.divRow q11 q13 10) (Tropic.Op.oneRow q11)
   have q204 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 10)
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q176 rfl
   let q206 := Tropic.Op.inv q11 10
   let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 9⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q208 := Tropic.X.NF.scale q11 q13 q206 q174 q207 9 1 0 9 rfl q204 (Tropic.X.NF.one q11) q205
   have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q176 rfl
   have q210 := Tropic.X.NF.scale q11 q206 q154 q207 q207 0 1 0 0 rfl q203 q208 q209
   let q211 := Scale.R.val q4 + Scale.R.val q6
   let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 1 q60)
   have q213 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q162 q212
   have q214 := Tropic.X.NF.add q11 q22 q64 q211 q162 q212 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q162 q212) (@Eq.refl (Hy ℝ) q211) (Tropic.X.NF.atom q11 q22) q65 q213
   have q215 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q216 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q195 q200
   have q217 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q11) q162 q212 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q67) q195 q200 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q195 q200) q215 q71 q216
   have q218 := Tropic.X.NF.mul _ q211 _ q155 _ _ _ (Tropic.Op.divRow q11 q211 q56) q214 (Tropic.X.NF.atom q11 q66) q217
   have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q207
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q207 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q169) q195 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q207 q221 q220
   have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q222 q219 q220
   have q224 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q154 q155) q210 q218 q223
   have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 9⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) q195 q207 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨0, 1, 0⟩) q169) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q226 q227 q114
   have q229 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q228 q225 q114
   have q233 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) q160 rfl
   have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q238 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q239 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q240 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q239
   have q241 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q240
   have q242 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q234 q241
   have q243 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q18 q22) (Tropic.X.NF.atom q11 q18) (Tropic.X.NF.atom q11 q22) q242
   have q245 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q246 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q234 q245 q114
   have q247 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q239)
   have q248 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q234 q247
   have q250 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q251 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q123)
   have q252 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q250 q251
   have q253 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q17 q18) (Tropic.X.NF.atom q11 q17) (Tropic.X.NF.atom q11 q18) q252
   have q254 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q17 q18)) (Tropic.Op.leSub q11 q17 q18) (@And.left _ _ (@Ej_trigger _))
   have q255 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q132 q250 q114
   have q256 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q253 q254) q255
   have q257 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q135 q240
   have q258 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q132 q241
   have q259 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q258 q257
   have q260 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q135
   have q261 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q135 q240 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q239) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q135 q250 q260
   have q269 := fun (q1 : ¬q3 ≤ q8) => have q236 := (fun (q54 : Tropic.Promo q11 true q24 q22) => have q188 := (fun (q183 : ¬Tropic.Cmp q11 q32 q22 q56) => have q184 := (Tropic.X.D.small q11 false q22 false q56 q163 q164 q183 :);
     have q186 := (Tropic.X.D.donePos q11 false q22 q162 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q184 q185) (Tropic.X.NF.atom q11 q22) :); (Tropic.Step.cmp_link q11 q32 q24 q22 (Tropic.Step.promo_cmp _ _ _ _ q54) q84 q186 :) :);
     have q189 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q84 :); have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q188) q189 :); have q191 := (Tropic.Step.of_zero _ q175 false
     (Tropic.X.clearEq q11 q56 q66 q174 rfl q190) :); have q198 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q156 _ _ _ q182 q191) q197 :); have q231 := (fun (q55 : Tropic.Good q11 true false q56) =>
     have q153 := (Tropic.Step.prod_sign _ _ _ q72 rfl false _ q152 (@Iff.mpr _ _ (@Tropic.Step.inv_good q11 q56 q66 rfl _ _) q55) :); have q202 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q156 false _ _ q73 q153) q198 q201 :);
     have q230 := (@Iff.mpr (Scale.R.val q3 ≤ Scale.R.val q8) (Tropic.Good q11 true true q156) (@Tropic.Op.leSub q11 _ _) (Tropic.X.D.doneNeg _ _ _ _ _ q202 q224 q229) :); (q1 (Iff.mpr (@RTrop.le z.G q3 q8) q230) :) :);
     have q232 := (Tropic.X.D.good q11 true q22 true q56 q163 q164 (Tropic.Step.sign_cover _ _ q231) :); have q235 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q232 q233) (Tropic.X.NF.atom q11 q22) q234 :);
     (Tropic.Step.promo_sign _ _ _ _ q54 q235 :) :); have q237 := (Tropic.X.D.lack q11 q24 true q22 q162 (Tropic.X.NF.atom q11 q22) q236 :); have q265 := (fun (q53 : ¬Tropic.Promo q11 true q24 q23) =>
     have q244 := (Tropic.X.D.lack q11 q24 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q159) q240) q243 q53 :); have q249 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q237 q238) (Tropic.X.D.negate _ _ _ _ _ q244 q246) q248 :); have q262 := (Tropic.X.D.plus _ _ _ _ _ _ q249 (Tropic.X.D.plus _ _ _ _ _ _ q127 q256 q259) q261 :);
     have q263 := (Tropic.X.D.doneNeg _ _ _ _ _ q262 (Tropic.X.NF.atom q11 q24) q122 :); (@Iff.mp (0 < q24) (¬Tropic.Good q11 true true q24) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q24) (@And.left _ _ (@Q_large _)) q263 :) :);
     have q266 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q265) :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 6 q23 9 rfl rfl) _ _ (Tropic.spot_intro q11 q28 0 q13 9 rfl rfl) q52
     (Tropic.Step.cmp_link _ q32 _ _ q266 q84) _ (@Tropic.Mag.plus q11 q28 q19 _ q88 _ (@Tropic.Mag.plus q11 q28 q19 _ q99 _ (@Tropic.Mag.weak q11 q28 q19 q32 q24 _ (Tropic.spot_intro q11 q28 8 q24 9 rfl rfl) q23 _
     (Tropic.spot_intro q11 q28 6 q23 9 rfl rfl) q266 q84 (Tropic.Mag.twoMark q11 q19)))) (@Tropic.checked q11 q28 _ 9 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q267) :)
   exact Classical.byContradiction q269)

set_option maxHeartbeats 4000000 in
theorem inner j {k} (h : k < EjN 9) :
    tick z j k < tick z j (k+1) ∧ ¬feeScale.Tiny (tick z j (k+1)-tick z j k).val := by
  rw [← sub_pos]
  have e : tick z j (k+1)-tick z j k = 1/(2*tier z 9)/(10*tier z 6) := by
    rw [tick,tick,atNine_step z h]; ring
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 1 / (2 * tier z 9)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q5 := q3 / (10 * tier z 6)
   let q6 := Scale.R.val q5
   have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 10 rfl)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Ej 9
   let q11 := Tropic.Step.one q9
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Ej 10) q11) (@Iff.refl _) q7
   have q13 := Tropic.Step.cmp_link q9 (Scale.v feeScale) (Ej 10) q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Ej 0
   let q15 := Ej 6
   let q16 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q14 q15) q10
   let q17 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 (Ej 10)) (Scale.v z.G)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q17)
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   let q20 := Scale.R.val (Scale.res z.G q15)
   let q21 := q15 - q20
   let q22 := Q 510000000
   let q23 := Tropic.Step.cost q9 q22
   let q24 := Scale.R.val q3 / Scale.R.val (10 * tier z 6)
   let q25 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9))
   let q26 := Tropic.Op.inv q9 q25
   let q27 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 10) (Scale.R.val (tier z 6))
   let q28 := Tropic.Op.inv q9 q27
   let q29 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (2 * tier z 9))
   let q30 := Scale.R.val (Scale.res z.G q10)
   let q31 := q10 - q30
   let q32 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q15) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 3 (fun h => q10)
                                      fun h => Tropic.Step.cost q9 q10))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)) (Tropic.fork q9 7 (fun h => Ej 50) (Tropic.fork q9 8 (fun h => q21)
                                      fun h => q23)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q22) fun h => q20) (Tropic.fork q9 12 (fun h => q24) (Tropic.fork q9 13 (fun h => q25) fun h => q26)))
     (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => q27) fun h => q28) (Tropic.fork q9 17 (fun h => q29) (Tropic.fork q9 18 (fun h => q30) fun h => q31)))) }
   have q33 := Tropic.spot_intro q9 q32 2 (Tropic.Step.cost q9 q15) 27 rfl rfl
   have q34 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rightMark _ _ _ _ q19)
   have q35 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q36 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q15 q11) (@Iff.refl _) q35
   let q37 := Tropic.Step.two q9
   have q38 := Tropic.Mag.weak q9 q32 q17 q37 q15 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) (Tropic.Step.cost q9 q15) (Tropic.Pack.spot (Nat.pow 27 2)) q33 (Tropic.Step.cost_lb q9 q15)
     (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q9 q17)
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q11 27 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q34 _ q38)
   have q40 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))))) 27 rfl rfl
   have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) q36 q13 _ q39 q40
   have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl)
   have q43 := Tropic.spot_intro q9 q32 4 (Tropic.Step.cost q9 q10) 27 rfl rfl
   have q44 := Tropic.Mag.marked _ _ _ _ _ q43 (@Tropic.Mag.rightMark q9 q17 _ q10 (Tropic.Mag.leftMark _ _ _ _ q18))
   have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q10 q11) (@Iff.refl _) q45
   have q47 := Tropic.Mag.weak q9 q32 q17 q37 q10 (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) (Tropic.Step.cost q9 q10) (Tropic.Pack.spot (Nat.pow 27 4)) q43 (Tropic.Step.cost_lb q9 q10)
     (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q9 q17)
   have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q42) _ (Tropic.Mag.plus _ _ _ _ q44 _ q47)
   have q49 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) q46 q13 _ q48 q49
   have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q42) _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.marked q9 q32 q17 _ _ (@Tropic.spot_intro q9 q32 6 _ 27 rfl rfl) (@Tropic.Mag.rightMark q9 q17 q16 _ q18)) _
     (@Tropic.Mag.weak q9 q32 q17 q37 _ _ (Tropic.spot_intro q9 q32 5 (Ej 10) 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q32 6 _ 27 rfl rfl) (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q9 q17)))
   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 5 (Ej 10) 27 rfl rfl) q12 q13 _ q51 (@Tropic.checked q9 q32 _ 27 rfl rfl)
   have q53 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q50) q52
   have q54 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 10) (Ej 50) q11) (@Iff.refl _) q54
   have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 7 (Ej 50) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.rightMark q9 q17 _ _
     (Tropic.Mag.rootMark q9 q17))
   have q57 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 7))))) 27 rfl rfl
   have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 7 (Ej 50) 27 rfl rfl) q55 q13 _ q56 q57
   have q61 := fun (q59 : ¬Tropic.Cmp q9 (Scale.v z.G) q15 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q17 _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q58) (@Tropic.Mag.forceOut q9 q32 q17 _ q11 _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q15 _ (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) q59 q13 _ q39 q40))
   have q62 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q61)
   have q63 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q11 q21) (@Iff.refl _) q62
   let q66 := Tropic.Step.zero q9
   have q70 := fun (q68 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q66 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q22 true q68)
   have q72 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q42)
   have q73 := Tropic.Mag.scaleLB q9 q32 q17 q22 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl)
   have q74 := Tropic.Mag.plus q9 q32 q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q72 (Tropic.Pack.spot (Nat.pow 27 9)) q73
   have q76 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q42)
   have q79 := fun (q77 : Tropic.Good q9 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q77)
   have q83 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl) (Tropic.Step.cost_lb q9 q22) q70 (Tropic.Mag.rootMark q9 q37)
   have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q37 q22 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q86 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) 27 rfl rfl
   have q88 := fun (q75 : Tropic.Cmp q9 q37 q23 q11) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q75 q79 (Tropic.Mag.rootMark q9 q37) :);
     have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q76 _ q80) (@Tropic.checked q9 q32 _ 27 rfl rfl) :); have q82 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl) q81 :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q42) _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) q85 q13 _ q84 q86 :); (Tropic.Mag.finish _ _ q87 :)
   have q89 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q32 9 q23 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) (Tropic.Step.cost_ub _ _ q88) q79 (Tropic.Mag.twoMark q9 q17)
   have q94 := fun (q67 : Tropic.Promo q9 true q22 q21) => have q71 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q70 :); have q90 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q32 8 q21 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q70 (Tropic.Mag.twoMark q9 q17) :); have q91 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) :);
     have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 8 q21 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q63 q71 _ q91 (@Tropic.checked q9 q32 _ 27 rfl rfl) :); have q93 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q53 q58) q92 :); (Tropic.Mag.finish _ _ q93 :)
   let q95 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q97 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q97
   have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q98
   have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q96 q99
   have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q15 q20) (Tropic.X.NF.atom q9 q15) (Tropic.X.NF.atom q9 q20) q100
   let q102 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q95
   let q103 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q102 q98
   have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q105 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q106 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q96 q104 q105
   have q107 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q22 true q21 q103 q101 q94) q106
   have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q97)
   have q111 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q96 q110
   have q112 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q14 q22)) (Tropic.Op.eqSub q9 q14 q22) (And.left (And.right (Ej_trigger 0)))
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q113 q114
   have q116 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q14 q22) (Tropic.X.NF.atom q9 q14) (Tropic.X.NF.atom q9 q22) q115
   have q117 := Tropic.X.D.good _ _ q22 _ _ _ q116 (Tropic.Step.of_zero _ _ false q112)
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q118 q114
   have q120 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q14 q15) (Tropic.X.NF.atom q9 q14) (Tropic.X.NF.atom q9 q15) q119
   have q121 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q14 q15)) (Tropic.Op.leSub q9 q14 q15) (@And.left _ _ (@Ej_trigger _))
   have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q122 q118 q105
   have q124 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q120 q121) q123
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q126 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q125 q98
   have q127 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q125 q98)
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q122 q126 q127
   have q129 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q125
   have q130 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q125 q98 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q97) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q125 q118 q129
   have q134 := fun (q65 : ¬Tropic.Promo q9 true q22 q20) => have q109 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q22 _ q20 _ (Tropic.X.NF.atom q9 q20) q65) q108 :); have q131 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q109 q107 q111) (Tropic.X.D.plus _ _ _ _ _ _ q117 q124 q128) q130 :); have q132 := (Tropic.X.D.doneNeg _ _ _ _ _ q131 (Tropic.X.NF.atom q9 q22) q113 :);
     (@Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q66 q22) (@And.left _ _ (@Q_large _)) q132 :)
   have q138 := fun (q136 : ¬Tropic.Cmp q9 (Scale.v z.G) q10 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q17 _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q58) (@Tropic.Mag.forceOut q9 q32 q17 _ q11 _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q10 _ (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) q136 q13 _ q48 q49))
   have q139 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q138)
   have q140 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q11 q31) (@Iff.refl _) q139
   have q147 := fun (q143 : Tropic.Promo q9 true q22 q31) => have q144 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q143) q70 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q32 19 q31 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q140 q144 _ (@Tropic.Mag.plus q9 q32 q17 _ q74 _ (@Tropic.Mag.plus q9 q32 q17 _ q89 _ (@Tropic.Mag.weak q9 q32 q17 q37 q22 _
     (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) q31 _ (Tropic.spot_intro q9 q32 19 q31 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q143) q70 (Tropic.Mag.twoMark q9 q17)))) (@Tropic.checked q9 q32 _ 27 rfl rfl) :);
     have q146 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q58) q145 :); (Tropic.Mag.finish _ _ q146 :)
   let q148 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q150 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q150
   have q152 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q151
   have q153 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q149 q152
   have q154 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q10 q30) (Tropic.X.NF.atom q9 q10) (Tropic.X.NF.atom q9 q30) q153
   let q155 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q148
   let q156 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q155 q151
   have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q149 q157 q105
   have q159 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q22 true q31 q156 q154 q147) q158
   have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q150)
   have q163 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q149 q162
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q165 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q164 q114
   have q166 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q14 q10) (Tropic.X.NF.atom q9 q14) (Tropic.X.NF.atom q9 q10) q165
   have q167 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q14 q10)) (Tropic.Op.leSub q9 q14 q10) (@And.left _ _ (@Ej_trigger _))
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q122 q164 q105
   have q169 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q166 q167) q168
   have q170 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q151 q125
   have q171 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q122 q152
   have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q171 q170
   have q173 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q125
   have q174 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) q151 q125 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q150) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q125 q164 q173
   have q178 := fun (q142 : ¬Tropic.Promo q9 true q22 q30) => have q161 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q22 _ q30 _ (Tropic.X.NF.atom q9 q30) q142) q160 :); have q175 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q161 q159 q163) (Tropic.X.D.plus _ _ _ _ _ _ q117 q169 q172) q174 :); have q176 := (Tropic.X.D.doneNeg _ _ _ _ _ q175 (Tropic.X.NF.atom q9 q22) q113 :);
     (@Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q66 q22) (@And.left _ _ (@Q_large _)) q176 :)
   let q180 := Tropic.Mag.join q9 q16 (Scale.v feeScale)
   have q181 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q180)
   have q182 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q181)
   have q183 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q9 q180)
   have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q33 q182) _ q183
   have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _ q42) _ q184
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) q36 q13 _ q185 q40
   have q187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q180 _ q42) _ (@Tropic.Mag.plus q9 q32 q180 _ (@Tropic.Mag.marked q9 q32 q180 q10 _ q43 (@Tropic.Mag.rightMark q9 q180 _ q10 q181)) _ (@Tropic.Mag.weak q9 q32 q180 q37 q10 _
     (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q9 q180)))
   have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) q46 q13 _ q187 q49
   have q189 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q180)
   have q190 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 5 (Ej 10) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q189
   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 5 (Ej 10) 27 rfl rfl) q12 q13 _ q190 (@Tropic.checked q9 q32 _ 27 rfl rfl)
   have q192 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q188) q191
   have q197 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q178)
   have q198 := Tropic.Op.scaleMul q9 2 q30 q25 1 2 rfl (Tropic.Op.castRow q9 2)
   have q199 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q148
   have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q199 rfl
   let q201 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q148
   let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q148
   have q203 := Tropic.X.NF.scale q9 q30 q25 q201 q202 0 2 1 0 rfl q198 (Tropic.X.NF.atom q9 q30) q200
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
   have q207 := fun (q196 : ¬Tropic.Cmp q9 q37 q30 q25) => have q204 := (Tropic.X.D.small q9 false q30 false q25 q202 q203 q196 :); have q206 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q204 q205)
     (Tropic.X.NF.atom q9 q30) :); (Tropic.Step.cmp_link _ q37 _ _ q197 q70 q206 :)
   have q208 := Tropic.Op.scaleMul _ _ _ q29 _ _ (Tropic.Op.divRow q9 q11 q25) (Tropic.Op.oneRow q9)
   let q209 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q210 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q209
   have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 (@Eq.refl Bool true)
   let q212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q209
   have q213 := Tropic.X.NF.scale q9 q26 q29 q212 q212 0 1 0 0 (@Eq.refl Bool true) q208 (Tropic.X.NF.atom q9 q26) q211
   have q218 := fun (q195 : ¬Tropic.Cmp q9 q37 q26 q29) => have q214 := (Tropic.X.D.small q9 false q26 false q29 q212 q213 q195 :); have q215 := (Tropic.X.D.donePos _ _ _ _ q214 (Tropic.X.NF.atom q9 q26) :); have q216 := (Iff.mp
     (Tropic.Step.inv_good q9 q25 q26 rfl false false) q215 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) (Tropic.Step.cmp_link _ q37 _ _ q197 q70) q216 :)
   have q221 := fun (q219 : Tropic.Good q9 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) (Tropic.Step.cmp_link _ q37 _ _ q197 q70) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q25 q26 rfl false false) q219)
   have q222 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q218) q221
   have q225 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q134)
   have q226 := Tropic.Op.scaleMul q9 10 q20 q27 1 10 rfl (Tropic.Op.castRow q9 10)
   have q227 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q95
   have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q227 rfl
   let q229 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q95
   let q230 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨10, 0, 0⟩) q95
   have q231 := Tropic.X.NF.scale q9 q20 q27 q229 q230 0 10 9 0 rfl q226 (Tropic.X.NF.atom q9 q20) q228
   have q233 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q227 rfl
   have q235 := fun (q224 : ¬Tropic.Cmp q9 q37 q20 q27) => have q232 := (Tropic.X.D.small q9 false q20 false q27 q230 q231 q224 :); have q234 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q232 q233)
     (Tropic.X.NF.atom q9 q20) :); (Tropic.Step.cmp_link _ q37 _ _ q225 q70 q234 :)
   have q237 := fun (q223 : Tropic.Good q9 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) (Tropic.Step.cmp_link _ q37 _ _ q225 q70) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q27 q28 rfl _ _) q223)
   have q241 := fun (q239 : ¬Tropic.Good q9 true false q30) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q178) (Tropic.Step.sign_cover _ _ q239)
   have q242 := Tropic.X.D.good q9 true q25 false q30 q201 (Tropic.X.NF.atom q9 q30) (Classical.byContradiction q241)
   have q243 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q242 q200) q203
   have q244 := Iff.mpr (Tropic.Step.inv_good q9 q25 q26 rfl true false) q243
   have q245 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q209 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q252 := fun (q238 : ¬Tropic.Good q9 true false q29) => have q246 := (Tropic.X.D.good q9 true q26 true q29 q212 q213 (Tropic.Step.sign_cover _ _ q238) :); have q248 := (Tropic.X.D.negate q9 true q26 q212 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q209) q246 q247 :); have q249 := (Tropic.X.D.doneNeg _ _ _ _ _ q248 (Tropic.X.NF.atom q9 q26) q245 :); have q250 := (Iff.mp (Tropic.Step.inv_good q9 q25 q26 rfl false false)
     (Tropic.Step.sign_zero _ _ q244 q249) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) (Tropic.Step.cmp_link _ q37 _ _ q197 q70) q250 :)
   have q255 := fun (q253 : ¬Tropic.Good q9 true false q20) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q134) (Tropic.Step.sign_cover _ _ q253)
   have q256 := Tropic.X.D.good q9 true q27 false q20 q229 (Tropic.X.NF.atom q9 q20) (Classical.byContradiction q255)
   have q257 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q256 q228) q231
   have q258 := Iff.mpr (Tropic.Step.inv_good q9 q27 q28 rfl true false) q257
   have q259 := Tropic.Step.prod_sign q9 q29 q28 q24 (Tropic.Op.divRow q9 q29 q27) false false (Classical.byContradiction q252) q258
   have q261 := fun (q194 : Tropic.Good q9 true true q24) => Tropic.Step.prod_nz _ q29 _ q24 (Tropic.Op.divRow q9 q29 q27) q222 q237 (Tropic.Step.sign_zero _ _ q259 q194)
   have q262 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q6) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q66 q24) q261
   have q267 := Tropic.Step.prod_nz _ q29 _ q24 (Tropic.Op.divRow q9 q29 q27) q222 q237
   have q268 := Tropic.Mag.ofUnit _ _ q180 _ (Tropic.Mag.negUnit _ _ _ q42)
   have q269 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) (Tropic.Step.cmp_link _ q37 _ _ q197 q70)
   have q270 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q32 13 q25 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 14 q26 27 rfl rfl) (@Eq.refl (Hy ℝ) q26) q269
   have q271 := Tropic.Mag.ofUnit q9 q32 q180 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) q270
   have q272 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) (Tropic.Step.cmp_link _ q37 _ _ q225 q70)
   have q273 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q32 15 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 16 q28 27 rfl rfl) (@Eq.refl (Hy ℝ) q28) q272
   have q274 := Tropic.Mag.ofUnit q9 q32 q180 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) q273
   have q275 := Tropic.Mag.plus q9 q32 q180 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) q271 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) q274
   have q276 := Tropic.Mag.ofUnit _ _ q180 _ (@Tropic.Mag.negUnit q9 q32 _ (@Tropic.Mag.ofMul q9 q32 q29 _ (@Tropic.spot_intro q9 q32 17 q29 27 rfl rfl) q28 _ (Tropic.spot_intro q9 q32 16 q28 27 rfl rfl) q24 _
     (Tropic.spot_intro q9 q32 12 q24 27 rfl rfl) (Tropic.Op.divRow q9 q29 q27) q267))
   have q277 := Tropic.Mag.plus _ _ _ _ q276 _ (@Tropic.Mag.plus q9 q32 q180 _ (@Tropic.Mag.marked q9 q32 q180 q10 _ q43 (@Tropic.Mag.rightMark q9 q180 _ q10 q181)) _ (@Tropic.Mag.weak q9 q32 q180 q37 q10 _
     (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q9 q180)))
   have q278 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q268 _ q275) _ q277
   have q283 := fun (q279 : ¬Tropic.Cmp q9 q37 q25 q30) => have q280 := (Tropic.X.D.small q9 false q25 false q30 q201 (Tropic.X.NF.atom q9 q30) q279 :); have q281 := (Tropic.X.D.scale q9 false q25 false 2 0 q201 q202 q280 q200 :);
     (Tropic.Step.cmp_link q9 q37 q30 q25 (Classical.byContradiction q207) (Tropic.Step.cmp_link _ q37 _ _ q197 q70) (Tropic.X.D.donePos q9 false q25 q202 q281 q203) :)
   have q284 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 13 q25 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 18 q30 27 rfl rfl) (Classical.byContradiction q283) q269 (Tropic.Mag.twoMark q9 q180)
   have q285 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q33 q182) _ (Tropic.Mag.plus _ _ _ _ q183 _ q284)
   have q286 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 14 q26 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 17 q29 27 rfl rfl) (Classical.byContradiction q218) q221 (Tropic.Mag.twoMark q9 q180)
   have q291 := fun (q287 : ¬Tropic.Cmp q9 q37 q27 q20) => have q288 := (Tropic.X.D.small q9 false q27 false q20 q229 (Tropic.X.NF.atom q9 q20) q287 :); have q289 := (Tropic.X.D.scale q9 false q27 false 10 0 q229 q230 q288 q228 :);
     (Tropic.Step.cmp_link q9 q37 q20 q27 (Classical.byContradiction q235) (Tropic.Step.cmp_link _ q37 _ _ q225 q70) (Tropic.X.D.donePos q9 false q27 q230 q289 q231) :)
   have q292 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 15 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) (Classical.byContradiction q291) q272 (Tropic.Mag.twoMark q9 q180)
   have q299 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q155
   have q300 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q155 q151 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q150) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q155 q164 q299
   have q309 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 15 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) (Classical.byContradiction q291) q272 (Tropic.Mag.twoMark q9 q17)
   have q316 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q102
   have q317 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q102 q98 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q97) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q102 q118 q316
   have q327 := fun (q1 : ¬(0 < q5 ∧ ¬Scale.Tiny feeScale q6)) => have q265 := (fun (q193 : ¬¬Grow (Scale.v feeScale) 1 q6) => have q263 := (@Iff.mpr _ (¬¬Grow (Scale.v feeScale) 1 q6) (Iff.refl (¬Scale.Tiny feeScale q6)) q193 :);
     have q264 := (And.intro (Iff.mpr (@RTrop.lt z.G 0 q5) q262) q263 :); (q1 q264 :) :); have q266 := (@Iff.mp _ (¬Tropic.Cmp q9 (Scale.v feeScale) q11 q24) (@Iff.refl _) (Classical.byContradiction q265) :);
     have q307 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 q17 _ (@Tropic.Mag.negUnit q9 q32 _ (@Tropic.Mag.ofMul q9 q32 q29 _ (Tropic.spot_intro q9 q32 17 q29 27 rfl rfl) q28 _ (Tropic.spot_intro q9 q32 16 q28 27 rfl rfl) q24 _
     (Tropic.spot_intro q9 q32 12 q24 27 rfl rfl) (Tropic.Op.divRow q9 q29 q27) q267))) _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.strong q9 q32 q17 _ q24 _ (Tropic.spot_intro q9 q32 12 q24 27 rfl rfl) q11 _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q266 q267) _ q34) :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.times q9 q32 q17 _ q72 2) _ (@Tropic.Mag.plus q9 q32 q17 _
     (@Tropic.Mag.ofUnit q9 q32 q17 _ q270) _ (@Tropic.Mag.ofUnit q9 q32 q17 _ q273))) _ q307 :); have q314 := (fun (q135 : Tropic.Promo q9 true q20 q15) => have q297 := (fun (q179 : Tropic.Cmp q9 q37 q30 q10) =>
     have q293 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q286 _ q292) _ (@Tropic.Mag.plus q9 q32 q180 _ (@Tropic.Mag.weak q9 q32 q180 q37 q20 _ (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) q15 _
     (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) (@Tropic.Step.promo_cmp q9 q20 q15 _ q135) (Tropic.Step.cmp_link _ q37 _ _ q225 q70) (Tropic.Mag.twoMark q9 q180)) _ (@Tropic.Mag.weak q9 q32 q180 q37 q30 _
     (Tropic.spot_intro q9 q32 18 q30 27 rfl rfl) q10 _ (Tropic.spot_intro q9 q32 3 q10 27 rfl rfl) q179 (Tropic.Step.cmp_link _ q37 _ _ q197 q70) (Tropic.Mag.twoMark q9 q180))) :); have q294 := (Tropic.Mag.plus _ _ _ _ q278 _
     (Tropic.Mag.plus _ _ _ _ q285 _ q293) :); have q295 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 12 q24 27 rfl rfl) _ _ (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q266 q267 _ q294 (@Tropic.checked q9 q32 _ 27 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q295) :) :); have q298 := (Tropic.X.D.small q9 true q30 true q10 q151 (Tropic.X.NF.atom q9 q10) q297 :); have q304 := (fun
     (q141 : ¬Tropic.Promo q9 false q30 q31) => have q301 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q298 q157) (Tropic.X.D.lack _ _ _ _ _ q154 q141) q300 :); have q302 := (Tropic.X.D.doneNeg _ _ _ _ _ q301
     (Tropic.X.NF.atom q9 q30) q149 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q178) q302 :) :); have q305 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q304) :);
     have q306 := (Tropic.Step.cmp_link _ q37 _ _ q305 (Tropic.Step.cmp_link _ q37 _ _ q197 q70) :); have q310 := (Tropic.Mag.plus _ _ _ _ q309 _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.weak q9 q32 q17 q37 q20 _
     (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) q15 _ (Tropic.spot_intro q9 q32 1 q15 27 rfl rfl) (@Tropic.Step.promo_cmp q9 q20 q15 _ q135) (Tropic.Step.cmp_link _ q37 _ _ q225 q70) (Tropic.Mag.twoMark q9 q17)) _
     (@Tropic.Mag.weak q9 q32 q17 q37 q30 _ (Tropic.spot_intro q9 q32 18 q30 27 rfl rfl) q31 _ (Tropic.spot_intro q9 q32 19 q31 27 rfl rfl) q305 (Tropic.Step.cmp_link _ q37 _ _ q197 q70) (Tropic.Mag.twoMark q9 q17))) :);
     have q311 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q32 q17 _ q38 _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.weak q9 q32 q17 q37 q25 _ (Tropic.spot_intro q9 q32 13 q25 27 rfl rfl) q30 _
     (Tropic.spot_intro q9 q32 18 q30 27 rfl rfl) (Classical.byContradiction q283) q269 (Tropic.Mag.twoMark q9 q17)) _ (@Tropic.Mag.weak q9 q32 q17 q37 q26 _ (Tropic.spot_intro q9 q32 14 q26 27 rfl rfl) q29 _
     (Tropic.spot_intro q9 q32 17 q29 27 rfl rfl) (Classical.byContradiction q218) q221 (Tropic.Mag.twoMark q9 q17)))) _ q310 :); have q312 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 19 q31 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q140 q306 _ (Tropic.Mag.plus _ _ _ _ q308 _ q311) (@Tropic.checked q9 q32 _ 27 rfl (@Eq.refl Bool true)) :); have q313 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q53 q58) q312 :); (Tropic.Mag.finish _ _ q313 :) :); have q315 := (Tropic.X.D.lack q9 q20 true q15 q98 (Tropic.X.NF.atom q9 q15) q314 :); have q321 := (fun (q64 : ¬Tropic.Promo q9 false q20 q21) =>
     have q318 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q315 q104) (Tropic.X.D.lack _ _ _ _ _ q101 q64) q317 :); have q319 := (Tropic.X.D.doneNeg _ _ _ _ _ q318 (Tropic.X.NF.atom q9 q20) q96 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q134) q319 :) :); have q322 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q321) :); have q323 := (Tropic.Step.cmp_link _ q37 _ _ q322
     (Tropic.Step.cmp_link _ q37 _ _ q225 q70) :); have q324 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.plus q9 q32 q17 _ q89 _ (@Tropic.Mag.plus q9 q32 q17 _ (@Tropic.Mag.weak q9 q32 q17 q37 q22 _
     (Tropic.spot_intro q9 q32 10 q22 27 rfl rfl) q20 _ (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) q225 q70 (Tropic.Mag.twoMark q9 q17)) _ (@Tropic.Mag.weak q9 q32 q17 q37 q20 _ (Tropic.spot_intro q9 q32 11 q20 27 rfl rfl) q21 _
     (Tropic.spot_intro q9 q32 8 q21 27 rfl rfl) q322 (Tropic.Step.cmp_link _ q37 _ _ q225 q70) (Tropic.Mag.twoMark q9 q17)))) :); have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 8 q21 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q32 0 q11 27 rfl rfl) q63 q323 _ q324 (@Tropic.checked q9 q32 _ 27 rfl (@Eq.refl Bool true)) :); have q326 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q58) q325 :);
     (Tropic.Mag.finish _ _ q326 :)
   exact Classical.byContradiction q327)

set_option maxHeartbeats 4000000 in
theorem outer {j} (h : j < EjN 6) (k l) :
    1/(20*tier z 6) ≤ tick z (j+1) l - tick z j k ∧
      tick z (j+1) l - tick z j k ≤ 1/tier z 6 := by
  unfold tick
  rw [atSix_step z h,← sub_div]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q3 := tier z 6
   let q4 := 1 / (20 * q3)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := 2 * tier z 9
   let q7 := atNine z l / q6
   let q8 := atSix z j + 1 + q7
   let q9 := atNine z k / q6
   let q10 := atSix z j + q9
   let q11 := q8 - q10
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q13 := q11 / (10 * q3)
   have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
   let q17 := Scale.R.val q11 / Scale.R.val (10 * q3)
   let q18 := @Tropic.Op.sub q16 q17 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val q3))
   let q20 := @Tropic.Op.sub q16 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * q3))) q17
   let q23 := Q 510000000
   let q24 := Ej 6
   let q25 := Scale.R.val (Scale.res z.G q24)
   let q27 := q24 - q25
   have q28 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
   let q29 := Ej 9
   let q30 := Tropic.Step.one q16
   have q31 := @Iff.mp _ (¬Tropic.Cmp q16 q29 (Ej 50) q30) (@Iff.refl _) q28
   let q32 := Scale.v z.G
   have q33 := Tropic.Step.cmp_link q16 q32 (Ej 50) q30 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q31)
   have q34 := Tropic.Mag.rootMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Ej 0) q24) q29) q32)
   have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
   let q36 := Scale.R.val (Scale.res z.G q29)
   let q37 := q29 - q36
   let q38 := Tropic.Step.cost q16 q23
   have q39 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h => q27))) }) 2
     (Tropic.Step.cost q16 q24) 9 rfl rfl
   have q40 := Tropic.Mag.marked _ _ _ _ _ q39 (Tropic.Mag.rightMark _ _ _ _ q35)
   have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q16 (Ej 0) q24 q30) (@Iff.refl _) q41
   let q43 := Tropic.Step.two q16
   have q44 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h =>
     q27))) }) 1 q24 9 rfl rfl
   have q45 := Tropic.Mag.twoMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Ej 0) q24) q29) q32)
   have q46 := Tropic.Mag.weak _ _ _ q43 _ _ q44 _ _ q39 (Tropic.Step.cost_lb q16 q24) (Tropic.Step.cmp_z _ _ _ _ q42) q45
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ _ _ (@Tropic.Mag.ofOne q16 _ _ (@Tropic.spot_intro q16 _ 0 q30 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q40 _ q46)
   have q48 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h =>
     q27))) }) 0 q30 9 rfl rfl
   have q49 := Tropic.checked q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                       Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h => q27))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q44 q42 q33 _ q47 q49
   have q51 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 9 rfl)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q16 q24 q29 q30) (@Iff.refl _) q51
   have q53 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h =>
     q27))) }) 3 q29 9 rfl rfl
   have q54 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h => q27))) }) 4
     (Tropic.Step.cost q16 q29) 9 rfl rfl
   have q55 := Tropic.Mag.weak _ _ _ q43 _ _ q53 _ _ q54 (Tropic.Step.cost_lb q16 q29) (Tropic.Step.cmp_z _ _ _ _ q52) q45
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q16 _ _ q29 _ (@Tropic.spot_intro q16 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q16 _ _ q29 (Tropic.Mag.leftMark _ _ _ _ q34))) _ q55
   have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 _ _ _ (@Tropic.Mag.ofOne q16 _ _ q48)) _ q56
   have q58 := Tropic.checked q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                       Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h => q27))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
   have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q53 q52 q33 _ q57 q58
   have q60 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q59) (@Tropic.Mag.forceOut q16 _ _ q29 q30 _ q48 _ _ (@Tropic.spot_intro q16 _ 5 _ 9 rfl rfl) q31 q33 _ (@Tropic.Mag.weak q16 _ _ q32 _ _
     (@Tropic.spot_intro q16 _ 5 _ 9 rfl rfl) q30 _ q48 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.rightMark q16 _ _ q32 q34)) (@Tropic.checked q16 _ _ 9 rfl rfl))
   have q63 := fun (q61 : ¬Tropic.Cmp q16 q32 q24 q30) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q16 _ _ q32 q60 (@Tropic.Mag.forceOut q16 _ _ q32 q30 _ q48 q24 _ q44 q61 q33 _ q47 q49))
   have q64 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q24) (Classical.byContradiction q63)
   have q65 := @Iff.mp _ (¬Tropic.Cmp q16 q32 q30 q27) (@Iff.refl _) q64
   have q68 := fun (q66 : Tropic.Good q16 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q16 true true q23) (Tropic.Op.ltNot q16 (Tropic.Step.zero q16) q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q16 q23 true q66)
   have q70 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Ej 0) q24) q29) q32) _ (@Tropic.Mag.negUnit q16 _ _ (@Tropic.Mag.ofOne q16 _ _ q48))
   have q71 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h =>
     q27))) }) 7 q38 9 rfl rfl
   have q72 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Ej 0) q24) q29) q32) _ _ q71
   have q76 := fun (q74 : Tropic.Good q16 false false q38) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
   have q79 := Tropic.spot_intro q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                          Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h =>
     q27))) }) 8 q23 9 rfl rfl
   have q80 := @Iff.mp _ (¬Tropic.Cmp q16 q43 q23 q30) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q81 := Tropic.checked q16 ({ base := 9, env := Tropic.fork q16 4 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q30) fun h => q24) (Tropic.fork q16 2 (fun h => Tropic.Step.cost q16 q24) (Tropic.fork q16 3 (fun h => q29) fun h =>
                                       Tropic.Step.cost q16 q29))) (Tropic.fork q16 6 (Tropic.fork q16 5 (fun h => Ej 50) fun h => q37) (Tropic.fork q16 7 (fun h => q38) (Tropic.fork q16 8 (fun h => q23) fun h => q27))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7)))))) 9 rfl rfl
   have q83 := fun (q73 : Tropic.Cmp q16 q43 q38 q30) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ q48 q73 q76 (Tropic.Mag.rootMark q16 q43) :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q16 _ q43 q43 q23 _
     (@Tropic.spot_intro q16 _ 8 q23 9 rfl rfl) q38 _ q71 (@Tropic.Step.cost_lb q16 q23) q68 (@Tropic.Mag.rootMark q16 q43)) _ q77 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q79 q80 q33 _ q78 q81 :);
     (Tropic.Mag.finish _ _ q82 :)
   have q84 := Tropic.Mag.weak _ _ _ q43 _ _ q71 _ _ (@Tropic.spot_intro q16 _ 8 q23 9 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q76 q45
   have q89 := fun (q26 : Tropic.Promo q16 true q23 q27) => have q69 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q26) q68 :); have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.weak q16 _ _ q43 q23 _ q79 q27 _
     (@Tropic.spot_intro q16 _ 9 q27 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26) q68 q45) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q72) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q16 _ 9 q27 9 rfl rfl) _ _ q48 q65 q69 _ q86 (@Tropic.checked q16 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q87) :)
   let q90 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q93 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q91 q92
   have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q24 q25) (Tropic.X.NF.atom q16 q24) (Tropic.X.NF.atom q16 q25) q93
   have q95 := Tropic.X.D.lack q16 q23 true q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q90) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) q94 q89
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q16))
   have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q91 q96 q97
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q102 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q91 q101
   have q104 := @Iff.mp _ (Tropic.Good q16 false false (Tropic.Op.sub q16 (Ej 0) q23)) (Tropic.Op.eqSub q16 (Ej 0) q23) (And.left (And.right (Ej_trigger 0)))
   have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q107 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q105 q106
   have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (Ej 0) q23) (Tropic.X.NF.atom q16 (Ej 0)) (Tropic.X.NF.atom q16 q23) q107
   have q109 := Tropic.X.D.good _ _ q23 _ _ _ q108 (Tropic.Step.of_zero _ _ false q104)
   have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q110 q106
   have q112 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (Ej 0) q24) (Tropic.X.NF.atom q16 (Ej 0)) (Tropic.X.NF.atom q16 q24) q111
   have q113 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (Ej 0) q24)) (Tropic.Op.leSub q16 (Ej 0) q24) (@And.left _ _ (@Ej_trigger _))
   have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q114 q110 q97
   have q116 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q112 q113) q115
   have q117 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q114 q117
   have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q118 q119
   have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q122 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q110 q121
   have q126 := fun (q22 : ¬Tropic.Promo q16 true q23 q25) => have q100 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q16 q23 _ q25 _ (Tropic.X.NF.atom q16 q25) q22) q99 :); have q103 := (Tropic.X.D.plus _ _ _ _ _ _ q100
     (Tropic.X.D.negate _ _ _ _ _ q95 q98) q102 :); have q123 := (Tropic.X.D.plus _ _ _ _ _ _ q103 (Tropic.X.D.plus _ _ _ _ _ _ q109 q116 q120) q122 :); have q124 := (Tropic.X.D.doneNeg _ _ _ _ _ q123 (Tropic.X.NF.atom q16 q23) q105 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q16 true true q23) (Tropic.Op.ltNot q16 (Tropic.Step.zero q16) q23) (@And.left _ _ (@Q_large _)) q124 :)
   have q127 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q126)
   have q132 := fun (q130 : ¬Tropic.Cmp q16 q32 q29 q30) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q16 _ _ q32 q60 (@Tropic.Mag.forceOut q16 _ _ q32 q30 _ q48 q29 _ q53 q130 q33 _ q57 q58))
   have q133 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q29) (Classical.byContradiction q132)
   have q134 := @Iff.mp _ (¬Tropic.Cmp q16 q32 q30 q37) (@Iff.refl _) q133
   have q139 := fun (q129 : Tropic.Promo q16 true q23 q37) => have q135 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q68 :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q72) _
     (@Tropic.Mag.plus q16 _ _ _ q84 _ (@Tropic.Mag.weak q16 _ _ q43 q23 _ q79 q37 _ (@Tropic.spot_intro q16 _ 6 q37 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q129) q68 q45)) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q16 _ 6 q37 9 rfl rfl) _ _ q48 q134 q135 _ q136 (@Tropic.checked q16 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q137) :)
   let q140 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q143 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q141 q142
   have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q29 q36) (Tropic.X.NF.atom q16 q29) (Tropic.X.NF.atom q16 q36) q143
   have q145 := Tropic.X.D.lack q16 q23 true q37 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) q144 q139
   have q146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q141 q146 q97
   have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q151 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q141 q150
   have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q153 q106
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 (Ej 0) q29) (Tropic.X.NF.atom q16 (Ej 0)) (Tropic.X.NF.atom q16 q29) q154
   have q156 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (Ej 0) q29)) (Tropic.Op.leSub q16 (Ej 0) q29) (@And.left _ _ (@Ej_trigger _))
   have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q114 q153 q97
   have q158 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q155 q156) q157
   have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q23 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q114 q159 q160
   have q162 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q153 q121
   have q166 := fun (q128 : ¬Tropic.Promo q16 true q23 q36) => have q149 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q16 q23 _ q36 _ (Tropic.X.NF.atom q16 q36) q128) q148 :); have q152 := (Tropic.X.D.plus _ _ _ _ _ _ q149
     (Tropic.X.D.negate _ _ _ _ _ q145 q147) q151 :); have q163 := (Tropic.X.D.plus _ _ _ _ _ _ q152 (Tropic.X.D.plus _ _ _ _ _ _ q109 q158 q161) q162 :); have q164 := (Tropic.X.D.doneNeg _ _ _ _ _ q163 (Tropic.X.NF.atom q16 q23) q105 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q16 true true q23) (Tropic.Op.ltNot q16 (Tropic.Step.zero q16) q23) (@And.left _ _ (@Q_large _)) q164 :)
   have q167 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166)
   let q168 := Tropic.Op.mul q16 q25 q36
   have q169 := Tropic.Step.prod_nz q16 q25 q36 q168 rfl (Tropic.Step.cmp_link _ q43 _ _ q127 q68) (Tropic.Step.cmp_link _ q43 _ _ q167 q68)
   let q173 := Tropic.Op.inv q16 q25
   have q175 := fun (q172 : ¬Tropic.Good q16 true false q173) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q126) (@Iff.mp _ _ (@Tropic.Step.inv_good q16 q25 q173 rfl _ _) (@Tropic.Step.sign_cover q16 q173 q172))
   have q176 := Iff.mp (@Tropic.Step.inv_good q16 q25 _ rfl _ _) (Classical.byContradiction q175)
   have q179 := fun (q177 : ¬Tropic.Good q16 true false q36) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q166) (Tropic.Step.sign_cover _ _ q177)
   have q180 := Tropic.Step.prod_sign _ _ _ q168 rfl _ _ q176 (Classical.byContradiction q179)
   let q182 := Scale.R.val (atNine z l)
   let q183 := Tropic.Op.mul q16 q20 q168
   let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q185 := @Iff.mp _ (Tropic.Good q16 true false q182) (@RTrop.le z.G 0 (atNine z l)) (And.left (@atNine_bounds _ qi1 l))
   have q186 := Tropic.X.D.good _ _ q183 _ _ q184 (Tropic.X.NF.atom q16 q182) q185
   have q187 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) q187 rfl
   let q189 := Scale.R.val (atNine z k)
   have q190 := @Iff.mp (q189 ≤ Scale.R.val (tier z 9)) (Tropic.Good q16 true true (Tropic.Op.sub q16 q189 q36)) (Tropic.Op.leSub q16 q189 q36) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ (@atNine_bounds z qi1 k)))
   let q191 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q191)
   have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q141 q192
   have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q189 q36) (Tropic.X.NF.atom q16 q189) (Tropic.X.NF.atom q16 q36) q193
   have q195 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) q140
   have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) q195 rfl
   have q197 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) q191
   have q198 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨1, 0, 0⟩) (⟨0, 1, 19⟩) q197 rfl
   have q199 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191)
   have q200 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q196 q198 q199
   have q201 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q183 _ _ _ q194 q190) q200
   have q202 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191)
   have q203 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨0, 1, 19⟩) q191) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q204 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q202 q203
   have q205 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q186 q188) q201 q204
   let q206 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 9))
   let q207 := Tropic.Op.inv q16 q206
   let q208 := Tropic.Op.mul q16 q206 q207
   have q209 := Tropic.Op.scaleMul q16 2 q36 q206 1 2 rfl (Tropic.Op.castRow q16 2)
   have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q195 rfl
   let q211 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q140
   have q212 := Tropic.X.NF.scale q16 q36 q206 q211 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q140) 0 2 1 0 rfl q209 (Tropic.X.NF.atom q16 q36) q210
   have q213 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q214 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q213
   have q215 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q214 (@Eq.refl Bool true)
   have q216 := Tropic.X.NF.mul _ q206 _ q208 _ _ _ (@Eq.refl (Hy ℝ) q208) q212 (Tropic.X.NF.atom q16 q207) q215
   have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q219 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q217 q218
   have q220 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q208 q30) q216 (Tropic.X.NF.one q16) q219
   have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q187 rfl
   have q222 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q223 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q182 _ _ _ 1 q222
   have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q223 (@Eq.refl Bool true)
   have q225 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q226 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q221 q224 q225
   have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q195 rfl
   have q231 := fun (q227 : ¬Tropic.Cmp q16 q43 q36 q206) => have q229 := (Tropic.X.D.small q16 false q36 false q206 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) q140) q212 q227 :); have q230 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q229 q228) (Tropic.X.NF.atom q16 q36) :); (Tropic.Step.cmp_link _ q43 _ _ q167 q68 q230 :)
   have q232 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q231) (Tropic.Step.cmp_link _ q43 _ _ q167 q68)
   have q233 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 q208 q30) q184) false (Tropic.X.clearEq q16 q206 q207 q184 rfl q232)
   have q234 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q220 rfl q226) q233
   have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨0, 1, 0⟩) (⟨0, 1, 19⟩) q187 rfl
   have q236 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨2, 0, 0⟩) (⟨1, 0, 9⟩) q236 (@Eq.refl Bool true)
   have q238 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q239 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q237 q235 q238
   have q240 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q197 rfl
   have q241 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q197
   have q242 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q241
   have q243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q242 (@Eq.refl Bool true)
   let q244 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 q191
   have q245 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q191) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 q244))
   have q246 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q240 q243 q245
   have q247 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q208 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q191)) true (@Tropic.X.clearEq q16 q206 q207 _ rfl q232)
   have q248 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q220 rfl q246) q247
   have q249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) q197 rfl
   have q250 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)
   have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨2, 0, 0⟩) (⟨0, 1, 9⟩) q250 (@Eq.refl Bool true)
   have q252 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨1, 0, 19⟩) q191)
   have q253 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q251 q249 q252
   have q254 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))
   have q255 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q191)
   have q256 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q191) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨0, 1, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q257 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q254 q255 q256
   have q258 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q234 q239) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q248 q253) q257
   have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 q244))
   have q260 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)))
   have q261 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q259 q260
   have q262 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q191 (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
   have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q262 q263 q97
   have q265 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))))
   have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q261 q264 q265
   let q267 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 10) (Scale.R.val q3)
   let q268 := Tropic.Op.inv q16 q267
   let q269 := Tropic.Op.mul q16 q267 q268
   have q270 := Tropic.Op.scaleMul q16 10 q25 q267 1 10 rfl (Tropic.Op.castRow q16 10)
   have q271 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) q90
   have q272 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q271 rfl
   have q273 := Tropic.X.NF.scale q16 q25 q267 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q90) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨10, 0, 0⟩) q90) 0 10 9 0 rfl q270 (Tropic.X.NF.atom q16 q25) q272
   have q274 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q275 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q274
   have q276 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q275 (@Eq.refl Bool true)
   have q277 := Tropic.X.NF.mul _ q267 _ q269 _ _ _ (@Eq.refl (Hy ℝ) q269) q273 (Tropic.X.NF.atom q16 q268) q276
   have q278 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨10, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q279 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q217 q278
   have q280 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q269 q30) q277 (Tropic.X.NF.one q16) q279
   have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q195 rfl
   have q282 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q283 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q282
   have q284 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q283
   have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q284 (@Eq.refl Bool true)
   have q286 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨10, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q287 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q281 q285 q286
   have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   have q292 := fun (q288 : ¬Tropic.Cmp q16 q43 q25 q267) => have q290 := (Tropic.X.D.small q16 false q25 false q267 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨10, 0, 0⟩) q90) q273 q288 :); have q291 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q290 q289) (Tropic.X.NF.atom q16 q25) :); (Tropic.Step.cmp_link _ q43 _ _ q127 q68 q291 :)
   have q293 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q292) (Tropic.Step.cmp_link _ q43 _ _ q127 q68)
   have q294 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) q211) false (Tropic.X.clearEq q16 q267 q268 q211 rfl q293)
   have q295 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q287) q294
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q195 rfl
   have q297 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q297 (@Eq.refl Bool true)
   have q299 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q300 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q296 q298 q299
   have q301 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q189 _ _ _ 1 q282
   have q302 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q301
   have q303 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q302
   have q304 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q303
   have q305 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q304 rfl
   have q306 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q250 rfl
   have q307 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨10, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q308 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q306 q305 q307
   have q309 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))) true
     (@Tropic.X.clearEq q16 q267 q268 _ rfl q293)
   have q310 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q308) q309
   have q311 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) q250 rfl
   have q312 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))
   have q313 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) q312 (@Eq.refl Bool true)
   have q314 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q315 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q311 q313 q314
   have q316 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 q244))
   have q317 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q318 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q319 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q316 q317 q318
   have q320 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q295 q300) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q310 q315) q319
   have q321 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q282
   have q322 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q321
   have q323 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q182 _ _ _ 1 q322
   have q324 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q323
   have q325 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q324 rfl
   have q326 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
   have q327 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨10, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q328 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q326 q325 q327
   have q329 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) false (@Tropic.X.clearEq q16 q267 q268 _ rfl q293)
   have q330 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q328) q329
   have q331 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q236 rfl
   have q332 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))
   have q333 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q332 (@Eq.refl Bool true)
   have q334 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q335 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q331 q333 q334
   let q336 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val q3)
   let q337 := Tropic.Op.inv q16 q336
   let q338 := Tropic.Op.mul q16 q336 q337
   have q339 := Tropic.Op.scaleMul q16 20 q25 q336 1 20 rfl (Tropic.Op.castRow q16 20)
   have q340 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q271 rfl
   have q341 := Tropic.X.NF.scale q16 q25 q336 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q90) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨20, 0, 0⟩) q90) 0 20 19 0 rfl q339 (Tropic.X.NF.atom q16 q25) q340
   have q342 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q343 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q342
   have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q343 (@Eq.refl Bool true)
   have q345 := Tropic.X.NF.mul _ q336 _ q338 _ _ _ (@Eq.refl (Hy ℝ) q338) q341 (Tropic.X.NF.atom q16 q337) q344
   have q346 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨20, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q347 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q217 q346
   have q348 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q338 q30) q345 (Tropic.X.NF.one q16) q347
   have q349 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q337 _ _ _ 1 q195
   have q350 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q349
   have q351 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q350 (@Eq.refl Bool true)
   have q352 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨20, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
   have q353 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q281 q351 q352
   have q355 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   have q358 := fun (q354 : ¬Tropic.Cmp q16 q43 q25 q336) => have q356 := (Tropic.X.D.small q16 false q25 false q336 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨20, 0, 0⟩) q90) q341 q354 :); have q357 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q356 q355) (Tropic.X.NF.atom q16 q25) :); (Tropic.Step.cmp_link _ q43 _ _ q127 q68 q357 :)
   have q359 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q358) (Tropic.Step.cmp_link _ q43 _ _ q127 q68)
   have q360 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 q338 q30) q211) true (Tropic.X.clearEq q16 q336 q337 q211 rfl q359)
   have q361 := Tropic.X.D.good _ _ q183 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q348 rfl q353) q360
   have q362 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140))
   have q363 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) q362 (@Eq.refl Bool true)
   have q364 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140)
   have q365 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q363 q196 q364
   have q366 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
   have q367 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140)
   have q368 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q366 q367
   have q369 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140)) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q370 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q368 q369
   have q371 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q330 q335) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q361 q365) q370
   have q372 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨0, 1, 9⟩) (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
   have q373 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 q244))
   have q374 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q372 q373
   have q375 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q140)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)))
   have q376 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q374 q375
   have q377 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))
   have q378 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node
     (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q379 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q376 q377 q378
   have q380 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
   have q381 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
   have q382 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q380 q381
   have q383 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
   have q384 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q385 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q383 q384 q97
   have q386 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q382 q385 q381
   have q387 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))
   have q388 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q386 q387
   have q389 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q205 q258 q266) (Tropic.X.D.plus _ _ _ _ _ _ q320 q371 q379) q388
   let q390 := Scale.R.val (atSix z j)
   let q391 := q182 / Scale.R.val q6
   let q392 := Scale.R.val (atSix z j + 1) + Scale.R.val q7
   let q393 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q390 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   let q394 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   let q395 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q394) q393
   have q396 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) q393 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q397 := Tropic.X.NF.add _ q390 q30 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q390 (@Scale.R.val z.G 1)) _ _ _ rfl (Tropic.X.NF.atom q16 q390) (Tropic.X.NF.one q16) q396
   have q398 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q182 _ _ _ 1 q213
   have q399 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 (@Eq.refl Bool true)
   have q400 := Tropic.X.NF.mul _ q182 _ q391 _ _ _ (Tropic.Op.divRow q16 q182 q206) (Tropic.X.NF.atom q16 q182) (Tropic.X.NF.atom q16 q207) q399
   have q401 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q394
   have q402 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q394) q393
   have q403 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q401 q402
   have q404 := Tropic.X.NF.add q16 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q390 (@Scale.R.val z.G 1)) q391 q392 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q393) q394 q395 (@Eq.refl (Hy ℝ) q392) q397 q400 q403
   let q405 := q189 / Scale.R.val q6
   have q406 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) q191
   have q407 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q406
   have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q407 rfl
   have q409 := Tropic.X.NF.mul _ q189 _ q405 _ _ _ (Tropic.Op.divRow q16 q189 q206) (Tropic.X.NF.atom q16 q189) (Tropic.X.NF.atom q16 q207) q408
   let q410 := q390 + Scale.R.val q9
   let q411 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q244
   let q412 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) q411 q393
   have q413 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) q393 q411
   have q414 := Tropic.X.NF.add q16 q390 q405 q410 q393 q411 q412 (@Eq.refl (Hy ℝ) q410) (Tropic.X.NF.atom q16 q390) q409 q413
   have q415 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q416 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q417 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q415 q416
   have q418 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q417 q401
   have q419 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q418 q402
   let q420 := Scale.R.val q8 - Scale.R.val q10
   have q421 := Tropic.X.NF.sub _ q392 q410 q420 _ _ _ (@Tropic.Op.subRow q16 _ _) q404 q414 q419
   have q422 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q274 rfl
   have q423 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q189 _ _ _ 1 q274
   have q424 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q423
   have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q424 (@Eq.refl Bool true)
   have q426 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q427 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q422 q425 q426
   have q428 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q207 _ _ _ 1 q274
   have q429 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q182 _ _ _ 1 q428
   have q430 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 (@Eq.refl Bool true)
   have q431 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q432 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q427 q430 q431
   have q433 := Tropic.X.NF.mul _ q420 _ q17 _ _ _ (@Tropic.Op.divRow q16 _ q267) q421 (Tropic.X.NF.atom q16 q268) q432
   have q434 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q435 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q436 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q434 q435 q97
   have q437 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q438 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q436 q437 q97
   have q439 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q440 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q438 q439
   have q441 := Tropic.Op.subRow q16 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * q3))) q17
   have q442 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * q3))) _ _ (Tropic.Op.divRow q16 q30 q336) (Tropic.Op.oneRow q16)
   have q443 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q342 rfl
   have q444 := Tropic.X.NF.scale q16 q337 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * q3))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))) 0 1 0 0 (@Eq.refl Bool true) q442 (Tropic.X.NF.atom q16 q337) q443
   have q445 := Tropic.X.NF.sub _ _ _ _ _ _ _ q441 q444 q433 q440
   have q446 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q447 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q446
   have q448 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q447
   have q449 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q448 (@Eq.refl Bool true)
   have q450 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q283
   have q451 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q450 (@Eq.refl Bool true)
   have q452 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q453 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q449 q451 q452
   have q454 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q455 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q454
   have q456 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q182 _ _ _ 1 q455
   have q457 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q456
   have q458 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q457 rfl
   have q459 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))
   have q460 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q453 q458 q459
   have q461 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q349
   have q462 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q461 (@Eq.refl Bool true)
   have q463 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))
   have q464 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q462 q460 q463
   have q465 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q195
   have q466 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q465 rfl
   have q467 := Tropic.X.NF.mul q16 q25 q36 q168 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q90) q211 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 q140)) (@Eq.refl (Hy ℝ) q168) (Tropic.X.NF.atom q16 q25) (Tropic.X.NF.atom q16 q36) q466
   have q468 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q183) q445 q467 q464
   have q469 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q337 1 q140)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q470 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q471 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q472 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q470 q471 q97
   have q473 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q474 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q472 q473 q97
   have q475 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q469 q474 q97
   have q479 := fun (q19 : ¬Tropic.Good q16 true true q20) => have q171 := (fun (q170 : ¬Tropic.Good q16 true false q20) => q19 (Tropic.Step.sign_cover _ _ q170) :); have q181 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
     (Classical.byContradiction q171) q180 :); have q476 := (Tropic.Step.sign_zero _ _ q181 (Tropic.X.D.doneNeg _ _ _ _ _ q389 q468 q475) :); have q477 := (fun (q21 : ¬Tropic.Good q16 false false q20) =>
     Tropic.Step.prod_nz _ _ _ _ rfl q21 q169 q476 :); have q478 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q477) :); (q19 q478 :)
   have q480 := @Iff.mpr (Scale.R.val q4 ≤ Scale.R.val q13) (Tropic.Good q16 true true q20) (@Tropic.Op.leSub q16 _ q17) (Classical.byContradiction q479)
   let q488 := Tropic.Op.mul q16 q18 q168
   have q489 := @Iff.mp _ (Tropic.Good q16 true false q189) (@RTrop.le z.G 0 (atNine z k)) (And.left (@atNine_bounds _ qi1 k))
   have q490 := Tropic.X.D.good _ _ q488 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q191) (Tropic.X.NF.atom q16 q189) q489
   have q491 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) (⟨1, 0, 19⟩) q197 rfl
   have q492 := Tropic.X.D.good _ _ q488 _ _ q211 (Tropic.X.NF.atom q16 q36) (Classical.byContradiction q179)
   have q493 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨17, 0, 19⟩) (⟨1, 0, 0⟩) (⟨17, 0, 19⟩) q195 rfl
   have q494 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨17, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q191)
   have q495 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q492 q493) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q490 q491) q494
   have q496 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) q184
   have q497 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q141 q496
   have q498 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q182 q36) (Tropic.X.NF.atom q16 q182) (Tropic.X.NF.atom q16 q36) q497
   have q499 := @Iff.mp (q182 ≤ Scale.R.val (tier z 9)) (Tropic.Good q16 true true (Tropic.Op.sub q16 q182 q36)) (Tropic.Op.leSub q16 q182 q36) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ (@atNine_bounds _ qi1 l)))
   have q500 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨1, 0, 0⟩) (⟨0, 1, 19⟩) q187 rfl
   have q501 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q502 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q196 q500 q501
   have q503 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q488 _ _ _ q498 q499) q502
   have q504 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 q208 q30) q184) true (Tropic.X.clearEq q16 q206 q207 q184 rfl q232)
   have q505 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q220 rfl q226) q504
   have q506 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨0, 1, 0⟩) (⟨1, 0, 19⟩) q187 rfl
   have q507 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 19⟩) (⟨2, 0, 0⟩) (⟨0, 1, 9⟩) q236 rfl
   have q508 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))
   have q509 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q507 q506 q508
   have q510 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 19⟩) (⟨1, 0, 19⟩) rfl
   have q511 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q512 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q140))
   have q513 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q511 q510 q512
   have q514 := Tropic.X.D.plus _ _ _ _ _ _ q503 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q505 q509) q513
   have q515 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨17, 0, 19⟩) (⟨1, 0, 19⟩) (⟨9, 0, 9⟩) rfl
   have q516 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨9, 0, 9⟩) q140)
   have q517 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q515 q516
   have q518 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨9, 0, 9⟩) q140))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 19⟩) q191)
   have q519 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q517 q518
   have q520 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q208 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q191)) false (@Tropic.X.clearEq q16 q206 q207 _ rfl q232)
   have q521 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q220 rfl q246) q520
   have q522 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨0, 1, 0⟩) (⟨0, 1, 19⟩) q197 rfl
   have q523 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 19⟩) (⟨2, 0, 0⟩) (⟨1, 0, 9⟩) q250 rfl
   have q524 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨0, 1, 19⟩) q191)
   have q525 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q523 q522 q524
   have q526 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) q211) true (Tropic.X.clearEq q16 q267 q268 q211 rfl q293)
   have q527 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q287) q526
   have q528 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) q195 rfl
   have q529 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) q297 rfl
   have q530 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q531 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q528 q529 q530
   have q532 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨1, 0, 9⟩) q140)
   have q533 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q534 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191))
   have q535 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q532 q533 q534
   have q536 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q521 q525) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q527 q531) q535
   have q537 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244))) false
     (@Tropic.X.clearEq q16 q267 q268 _ rfl q293)
   have q538 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q308) q537
   have q539 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q250 rfl
   have q540 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q312 rfl
   have q541 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q542 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q539 q540 q541
   have q543 := Tropic.Step.of_zero _ (@Tropic.Op.mul q16 (Tropic.Op.sub q16 q269 q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) true (@Tropic.X.clearEq q16 q267 q268 _ rfl q293)
   have q544 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q280 rfl q328) q543
   have q545 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) q236 rfl
   have q546 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) q332 rfl
   have q547 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q548 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q545 q546 q547
   have q549 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q550 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q549
   have q551 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q550 (@Eq.refl Bool true)
   have q552 := Tropic.X.NF.mul _ q25 _ (Tropic.Op.mul q16 q25 q173) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q16 q25 q173)) (Tropic.X.NF.atom q16 q25) (Tropic.X.NF.atom q16 q173) q551
   have q553 := Tropic.Op.subRow q16 (Tropic.Op.mul q16 q25 q173) q30
   have q554 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q555 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q217 q554
   have q556 := Tropic.X.NF.sub _ _ _ _ _ _ _ q553 q552 (Tropic.X.NF.one q16) q555
   have q557 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))
   have q558 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q36 _ _ _ 1 q557
   have q559 := @Cash.Proof.preL _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q558
   have q560 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q559 (@Eq.refl Bool true)
   have q561 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q562 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q281 q560 q561
   have q563 := Tropic.X.clearEq q16 q25 q173 q211 rfl (Tropic.Step.cmp_link _ q43 _ _ q127 q68)
   have q564 := Tropic.Step.of_zero _ (Tropic.Op.mul q16 (Tropic.Op.sub q16 (Tropic.Op.mul q16 q25 q173) q30) q211) false q563
   have q565 := Tropic.X.D.good _ _ q488 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q556 rfl q562) q564
   have q566 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140)
   have q567 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q568 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))
   have q569 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q566 q567 q568
   have q570 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q544 q548) q565 q569
   have q571 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨0, 1, 0⟩) q140)
   have q572 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)))
   have q573 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q571 q572
   have q574 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q575 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))
   have q576 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q574 q575
   have q577 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q140) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node
     (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q578 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q573 q576 q577
   have q579 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q538 q542) q570 q578
   have q580 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 9, 9⟩) rfl
   have q581 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 q244) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
   have q582 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 9, 9⟩) q140)
   have q583 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q580 q581 q582
   have q584 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 9, 9⟩) q140)
   have q585 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q583 q584
   have q586 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q587 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))
   have q588 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q586 q587
   have q589 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))))))))
   have q590 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q588 q589
   have q591 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 9⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 9, 9⟩) q140))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 19⟩) q191)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))
   have q592 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q585 q590 q591
   have q593 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q191 (⟨1, 0, 19⟩) (⟨0, 1, 19⟩) rfl
   have q594 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q595 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q593 q594
   have q596 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q597 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q595 q596
   have q598 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q599 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q597 q598
   have q600 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q601 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q599 q600
   have q602 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q140 (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) rfl
   have q603 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q604 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q603 q602 q97
   have q605 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q606 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q604 q601 q605
   have q607 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q495 q514 q519) (Tropic.X.D.plus _ _ _ _ _ _ q536 q579 q592) q606
   have q608 := Tropic.Op.subRow q16 q17 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val q3))
   have q609 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val q3)) _ _ (Tropic.Op.divRow q16 q30 q25) (Tropic.Op.oneRow q16)
   have q610 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q549 rfl
   have q611 := Tropic.X.NF.scale q16 q173 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val q3)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))) 0 1 0 0 (@Eq.refl Bool true) q609 (Tropic.X.NF.atom q16 q173) q610
   have q612 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q613 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))
   have q614 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q612 q613
   have q615 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q614 q431
   have q616 := Tropic.X.NF.sub _ _ _ _ _ _ _ q608 q433 q611 q615
   have q617 := @Cash.Proof.preR _ (Tropic.X.NF.setup q16) q25 _ _ _ 1 q558
   have q618 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q617 (@Eq.refl Bool true)
   have q619 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q448 rfl
   have q620 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q450 rfl
   have q621 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))
   have q622 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q619 q620 q621
   have q623 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))
   have q624 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q618 q622 q623
   have q625 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q457 rfl
   have q626 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)))))))))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))))
   have q627 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ q624 q625 q626
   have q628 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q173 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q629 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q630 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q189 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q631 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q629 q630 q97
   have q632 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q628 q631 q97
   have q633 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q182 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q36 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q207 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q268 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q634 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q632 q633 q97
   have q635 := Tropic.X.D.doneNeg _ _ _ _ _ q607 (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q616 q467 q627) q634
   have q637 := fun (q1 : ¬(q4 ≤ q13 ∧ q13 ≤ 1 / q3)) => have q483 := (fun (q14 : Tropic.Good q16 false false q18) => have q481 := (@Iff.mpr (Scale.R.val q13 ≤ Scale.R.val (1 / q3)) (Tropic.Good q16 true true q18)
     (@Tropic.Op.leSub q16 q17 _) (Tropic.Step.of_zero _ _ true q14) :); have q482 := (And.intro (Iff.mpr (@RTrop.le z.G q4 q13) q480) (Iff.mpr (@RTrop.le z.G q13 (1 / q3)) q481) :); (q1 q482 :) :); have q486 := (fun
     (q484 : ¬Tropic.Good q16 true false q18) => have q485 := (And.intro (Iff.mpr (@RTrop.le z.G q4 q13) q480) (@Iff.mpr _ _ (@RTrop.le z.G q13 (1 / q3)) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q17 _)
     (@Tropic.Step.sign_cover q16 q18 q484))) :); (q1 q485 :) :); have q487 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Classical.byContradiction q486) q180 :);
     (Tropic.Step.prod_nz _ _ _ _ rfl q483 q169 (Tropic.Step.sign_zero _ _ q487 q635) :)
   exact Classical.byContradiction q637)

variable {z}

/-- Fine schedule of peaks from Quiver. -/
theorem schedule :
    ∃ y : ℕˢ → ℕˢ → p.V.Sector, Legal y ∧ ∀ j ≤ EjN 6, ∀ k ≤ EjN 9,
      d.Peak (tick z j k) p.base (y j k) := by
  obtain ⟨u,lu,e⟩ := d.quiver (by (suffices q0 : ∀ (capture capture_1 : ℕ), Finite (Fin (capture + 1) × Fin (capture_1 + 1)) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 6) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                        (EjN 6) 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :);
                                        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 6 + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Coarse _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q8 :); have q21 := (fun
                                        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (EjN 9) q4) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (EjN 9) 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) (@Transfer.tr_std q1 ℕ _)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                        (EjN 9 + 1) _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) (GermKit.U.standard Type) _ Fine _ (fun i => Fin (q4 i + 1)) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Coarse Fine) _ (fun i => Fin (q2 i + 1) × Fin (q4 i + 1)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.tr_readProp _
                                        (fun ρ => Finite ρ.2) _ _ q15 :); have q17 := (Transfer.tr_fact (IsHFinite (ProdObj Coarse Fine)) _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :);
                                        (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                      exact Transfer.doneClose _ _ q25); intro capture capture); infer_instance) tiny
    (fun a => tick z (hval (ifst a)) (hval (isnd a))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_tick z J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
                                                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 6 + 1)) J)
                                                            (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (EjN 6 + 1))) Fine) J) a))))) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9 + 1)) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coarse) (HFin (EjN 9 + 1))) J) a)))))
    (fun _ => ⟨(tick_bounds ..).1, (tick_bounds ..).2.trans (by norm_num)⟩)
  refine ⟨fun j k => u (ipair (roll _ j) (roll _ k)),by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         let q11 := EjN 6
                                                         let q12 := EjN 9
                                                         have q15 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                         have q35 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                         have q63 := Input.instLightGMarks z
                                                         let q64 := Space.prod m.C.zoneSpace m.C.zoneSpace
                                                         exact fun (q1 : Probe) => have q66 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q62 := (fun
                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El (fixed ℕ)) (q9 : Plot q8) => have q14 := (fun (q10 : NSA.Obj.El q6.obj) =>
                                                           @ipair._proof_1 Coarse Fine (roll q11 (q4 (ieval q7 q10))) (roll q12 (q8 q10)) :); have q16 := (@legal_auto _ _ _ q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                           (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Coarse) Fine) q6 :); have q34 := (fun
                                                           (q17 : NSA.Obj.El q6.obj) => have q33 := (fun (q18 : ShelfModel.Stage) => have q31 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 (q4 (ieval q7 q17)) q19) => have q29 := (fun
                                                           (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18 q11 q21) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q11 1) _
                                                           (@Transfer.Prog.models_push q18 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ q11 _ q21 (@Transfer.Prog.models_empty q18) q22) (@Transfer.tr_std q18 ℕ _)) :);
                                                           have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q11 + 1) _ (fun i => q21 i + 1) (@Transfer.Prog.models_empty q18) q23 :);
                                                           have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q21
                                                           (@Transfer.Prog.models_empty q18) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 (ieval q7 q17)) _ q19 q26 q20 :);
                                                           have q28 := (@Transfer.Prog.fits q18 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, roll._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                                                           (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (q4 (ieval q7 q17))) (HFin (q11 + 1)) (fun i =>
                                                           ⟨⟨PUnit.unit, q21 i⟩, q19 i⟩) q27 q25 :); (Transfer.doneBase q18 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q29 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q31 :) :); (Transfer.doneClose _ _ q33 :) :); have q36 := (@legal_auto _ _ _ q35
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q6 :); have q37 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :);
                                                           have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q36 (Plot.app (Plot.asLegal q5 q6) q37) :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => roll q11 (q4
                                                           (ieval q7 i))) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q38) :); have q57 := (fun (q40 : NSA.Obj.El q6.obj) => have q56 := (fun (q41 : ShelfModel.Stage) => have q54 := (fun
                                                           (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q41 (q8 q40) q42) => have q52 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q41 q12 q44) => have q46 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@instAddHy._proof_1 ℕ instAddNat q12 1) _ (@Transfer.Prog.models_push q41 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ q12 _ q44
                                                           (@Transfer.Prog.models_empty q41) q45) (@Transfer.tr_std q41 ℕ _)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q12 + 1) _ (fun i => q44 i + 1)
                                                           (@Transfer.Prog.models_empty q41) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ q12 _ q44 (@Transfer.Prog.models_empty q41) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q8 q40) _ q42 q49 q43 :);
                                                           have q51 := (@Transfer.Prog.fits q41 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, roll._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                                                           (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q12) (q8 q40)) (HFin (q12 + 1)) (fun i => ⟨⟨PUnit.unit, q44 i⟩, q42 i⟩) q50 q48 :);
                                                           (Transfer.doneBase q41 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q41 Type ℕ) q54 :) :); (Transfer.doneClose _ _ q56 :) :); have q58 := (@legal_auto _ _ _ q35 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                           (fixed ℕ) Transfer.Prog.empty q12) q6 :); have q59 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q9) :);
                                                           have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => roll q12 (q8 i)) q39 q59 :); (@Plot.app _ _ _ _ _ _ _ _ (lu q6) (fun i => ipair (roll q11 (q4 (ieval q7 i)))
                                                           (roll q12 (q8 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q60) :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Sector p.V) (internalSpace Dyn) q64 (fun i =>
                                                           instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => Sector.instLawProdZoneSpace) (fun i k => u (ipair (roll q11 (q4 i)) (roll q12 k))) q62 :) :);
                                                           (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (fixed ℕ) → Sector p.V) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) q64) (fun i =>
                                                              instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i j k => u (ipair (roll q11 j) (roll q12 k))) q66 :)),fun j hj k hk => ?_⟩
  simpa [hval_roll hj,hval_roll hk] using e (ipair (roll _ j) (roll _ k))

set_option maxHeartbeats 4000000 in
/-- A drop no greater than any drop along the fine chain can't be
  significantly positive (activation scale). -/
theorem quiet {x : ℕˢ → p.V.Sector} (lx : Legal x) (k : ℕˢ)
    (h : ∀ i : Link, (x k).mass - (x (k+1)).mass ≤
      (x (hval i)).mass - (x (hval i + 1)).mass) :
    (x k).mass.val ≤ₐ[activateScale.v] (x (k+1)).mass.val := by
  have b := Scale.sum_mono
    (f := fun i : Link => (x (hval i + 1)).mass - (x (hval i)).mass)
    (g := fun _ => (x (k+1)).mass - (x k).mass)
    (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Sector.legal_mass J) (legal_auto p.V J)) (Plot.app (lx J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
          (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
          (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9)) J) a))) (legal_auto 1 J)))))) (Plot.app
      (Plot.app (Sector.legal_mass J) (legal_auto p.V J)) (Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
      (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9)) J) a))))) (by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sector.mass (x (k + 1)) - Sector.mass (x k)) J) (fun i =>
      by linarith only [h i])
  rw [Legal.sum_step (f := fun j => (x j).mass) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Sector.legal_mass J) (legal_auto p.V J)) (Plot.app (lx J) a)) (EjN 9),
    Scale.sum_const,Link,hcard_hFin] at b
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := Input.instLightGMarks z
   let qq3 := Scale.R.val (Sector.mass (x k))
   let qq4 := Scale.R.val (Sector.mass (x (k + 1)))
   have qq5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Ej 0
   let qq9 := Tropic.Step.one qq7
   have qq10 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 (Ej 5) qq9) (@Iff.refl _) qq5
   have qq11 := Tropic.Step.cmp_link qq7 (Scale.v compileScale) (Ej 5) qq9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq10)
   let qq12 := Tropic.Mag.join qq7 qq8 (Ej 5)
   let qq13 := Tropic.Mag.join qq7 qq12 (Ej 8)
   let qq14 := Ej 9
   let qq15 := Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq13 qq14) (Scale.v z.G)
   have qq16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq15)
   have qq17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq16)
   let qq18 : (Hy ℝ) := hnatCast (EjN 9)
   let qq19 := Scale.R.val (Scale.res z.G qq18)
   let qq20 := qq18 - qq19
   let qq21 := Q 510000000
   let qq22 := Tropic.Step.cost qq7 (Scale.v activateScale)
   let qq23 := Tropic.Step.cost qq7 (Scale.v compileScale)
   let qq24 := qq3 - qq4
   let qq25 := max qq24 0
   let qq26 := qq4 - qq3
   let qq27 := qq19 * Scale.R.val (Sector.mass (x (k + 1)) - Sector.mass (x k))
   let qq28 := Scale.R.val (dim p.V)
   have qq29 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 2 (Tropic.Step.cost qq7 (Ej 5)) 17 rfl rfl
   have qq30 := Tropic.Mag.marked _ _ _ _ _ qq29 (Tropic.Mag.rightMark _ _ _ _ qq17)
   have qq31 := Tropic.Mag.plus _ _ _ _ qq30 _ (@Tropic.Mag.weak qq7 _ qq15 _ _ _ (@Tropic.spot_intro qq7 _ 1 _ 17 rfl rfl) _ _ qq29 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.twoMark qq7 qq15))
   have qq32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ _ _ (@Tropic.Mag.ofOne qq7 _ _ (@Tropic.spot_intro qq7 _ 0 qq9 17 rfl rfl))) _ qq31
   have qq33 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 0 qq9 17 rfl rfl
   have qq34 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 1 (Ej 5) 17 rfl rfl
   have qq35 := Tropic.checked qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 3
                                        (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h => Ej 50) (Tropic.fork qq7 8
                                        (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h => Scale.v activateScale) (Tropic.fork qq7 13
     (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27) fun h => qq28)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) 17 rfl rfl
   have qq36 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq10 qq11 _ qq32 qq35
   have qq37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 8 rfl)
   have qq38 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 5) (Ej 8) qq9) (@Iff.refl _) qq37
   let qq39 := Tropic.Step.two qq7
   have qq40 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 3 (Ej 8) 17 rfl rfl
   have qq41 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 4 (Tropic.Step.cost qq7 (Ej 8)) 17 rfl rfl
   have qq42 := Tropic.Mag.weak _ _ _ qq39 _ _ qq40 _ _ qq41 (Tropic.Step.cost_lb qq7 (Ej 8)) (Tropic.Step.cmp_z _ _ _ _ qq38) (Tropic.Mag.twoMark qq7 qq15)
   have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ qq15 _ _ (@Tropic.spot_intro qq7 _ 4 _ 17 rfl rfl) (@Tropic.Mag.rightMark qq7 qq15 qq12 _ (Tropic.Mag.leftMark _ _ _ _ qq16))) _ qq42
   have qq44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq15 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ qq43
   have qq45 := Tropic.checked qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 3
                                        (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h => Ej 50) (Tropic.fork qq7 8
                                        (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h => Scale.v activateScale) (Tropic.fork qq7 13
     (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27) fun h => qq28)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
   have qq46 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq40 qq38 qq11 _ qq44 qq45
   have qq47 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 9 rfl)
   have qq48 := @Iff.mp _ (¬Tropic.Cmp qq7 (Ej 8) qq14 qq9) (@Iff.refl _) qq47
   have qq49 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 5 qq14 17 rfl rfl
   have qq50 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 6 (Tropic.Step.cost qq7 qq14) 17 rfl rfl
   have qq51 := Tropic.Mag.weak _ _ _ qq39 _ _ qq49 _ _ qq50 (Tropic.Step.cost_lb qq7 qq14) (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.twoMark qq7 qq15)
   have qq52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ qq15 qq14 _ (@Tropic.spot_intro qq7 _ 6 _ 17 rfl rfl) (@Tropic.Mag.rightMark qq7 qq15 qq13 qq14 qq16)) _ qq51
   have qq53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq15 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ qq52
   have qq54 := Tropic.checked qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 3
                                        (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h => Ej 50) (Tropic.fork qq7 8
                                        (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h => Scale.v activateScale) (Tropic.fork qq7 13
     (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27) fun h => qq28)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) 17 rfl rfl
   have qq55 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq49 qq48 qq11 _ qq53 qq54
   have qq56 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq36 qq46) qq55
   have qq57 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
   have qq58 := @Iff.mp _ (¬Tropic.Cmp qq7 qq14 (Ej 50) qq9) (@Iff.refl _) qq57
   have qq59 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 7 _ 17 rfl rfl) _ _ qq33 (@high_size _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq58) (@Tropic.Mag.rightMark qq7 qq15 _ _ (Tropic.Mag.rootMark qq7 qq15))
   have qq60 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                           (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                           Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 7 (Ej 50) 17 rfl rfl
   have qq61 := Tropic.checked qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5)) (Tropic.fork qq7 3
                                        (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h => Ej 50) (Tropic.fork qq7 8
                                        (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h => Scale.v activateScale) (Tropic.fork qq7 13
     (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27) fun h => qq28)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) 17 rfl rfl
   have qq62 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq60 qq58 qq11 _ qq59 qq61
   let qq69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq72 qq73
   have qq75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq18 qq14) (Tropic.X.NF.atom qq7 qq18) (Tropic.X.NF.atom qq7 qq14) qq74
   have qq76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq18 qq14) (@EjN_cast _))
   have qq77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq79 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq78 qq72 qq77
   have qq80 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq18 _ _ _ qq75 qq76) qq79
   have qq81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq82 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq72 qq81
   have qq84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq87 := fun (qq63 : ¬Tropic.Cmp qq7 (Scale.v z.G) qq18 qq9) => have qq68 := (fun (qq64 : Tropic.Promo qq7 true qq18 qq14) => have qq65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 _ qq15 _ (@Tropic.Mag.ofUnit qq7 _ qq15 _
     (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ (@Tropic.Mag.marked qq7 _ qq15 qq14 _ qq50 (@Tropic.Mag.rightMark qq7 qq15 qq13 qq14 qq16))) _ (@Tropic.Mag.plus qq7 _ qq15 _ qq51 _ (@Tropic.Mag.weak qq7 _ qq15 qq39 qq18 _
     (@Tropic.spot_intro qq7 _ 10 qq18 17 rfl rfl) qq14 _ qq49 (@Tropic.Step.promo_cmp qq7 qq18 qq14 _ qq64) (@Tropic.Step.cmp_z qq7 _ qq18 qq9 qq63) (Tropic.Mag.twoMark qq7 qq15))) :); have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _
     (@Tropic.spot_intro qq7 _ 10 qq18 17 rfl rfl) qq63 qq11 _ qq65 (@Tropic.checked qq7 _ _ 17 rfl rfl) :); have qq67 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq62) qq66 :); (Tropic.Mag.finish _ _ qq67 :) :);
     have qq70 := (Tropic.X.D.lack qq7 qq18 true qq14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq69) (Tropic.X.NF.atom qq7 qq14) qq68 :); have qq83 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ qq70 qq71) qq80 qq82 :); have qq85 := (Tropic.X.D.doneNeg _ _ _ _ _ qq83 (Tropic.X.NF.atom qq7 qq18) qq84 :); have qq86 := (Tropic.Step.sign_zero qq7 qq18 (trop_hnatCast (EjN 9)) qq85 :);
     (Tropic.Step.cmp_z _ _ _ _ qq63 qq86 :)
   have qq88 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq18) (Classical.byContradiction qq87)
   have qq89 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v z.G) qq9 qq20) (@Iff.refl _) qq88
   let qq92 := Tropic.Step.zero qq7
   have qq93 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq8 qq21)) (Tropic.Op.eqSub qq7 qq8 qq21) (And.left (And.right (Ej_trigger 5)))
   have qq94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq95 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq94 qq95
   have qq97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq8 qq21) (Tropic.X.NF.atom qq7 qq8) (Tropic.X.NF.atom qq7 qq21) qq96
   have qq98 := Tropic.X.D.good _ _ qq21 _ _ _ qq97 (Tropic.Step.of_zero _ _ false qq93)
   have qq100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq101 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq102 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq100 qq101
   have qq104 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq18 qq14) (@EjN_cast _))
   have qq105 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq72 qq105
   have qq107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq8 qq14) (Tropic.X.NF.atom qq7 qq8) (Tropic.X.NF.atom qq7 qq14) qq106
   have qq108 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq8 qq14)) (Tropic.Op.leSub qq7 qq8 qq14) (@And.left _ _ (@Ej_trigger _))
   have qq109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq110 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq72 qq109 qq77
   have qq111 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq21 _ _ _ qq107 qq108) qq110
   have qq112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq113 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq72 qq112
   have qq114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq113 qq114
   have qq116 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ qq21 _ _ _ qq75 qq104) qq111 qq115
   have qq117 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq84 qq109 qq77
   have qq118 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq119 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq117 qq118
   have qq122 := fun (qq91 : ¬Tropic.Cmp qq7 qq39 qq21 qq18) => have qq99 := (Tropic.X.D.small qq7 true qq21 true qq18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) (Tropic.X.NF.atom qq7 qq18) qq91 :); have qq103 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq99 qq78) qq98 qq102 :); have qq120 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ qq103 qq116 qq119) (Tropic.X.NF.atom qq7 qq21) qq94 :); (@Iff.mp (0 < qq21) (¬Tropic.Good qq7 true true qq21) (Tropic.Op.ltNot qq7 qq92 qq21) (@And.left _ _ (@Q_large _)) qq120 :)
   have qq125 := fun (qq123 : Tropic.Good qq7 false false qq21) => @Iff.mp (0 < qq21) (¬Tropic.Good qq7 true true qq21) (Tropic.Op.ltNot qq7 qq92 qq21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq7 qq21 true qq123)
   have qq133 := fun (qq129 : ¬Tropic.Promo qq7 true qq18 qq14) => have qq130 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus qq7 _ qq18 _ _ _ (@Tropic.X.D.negate qq7 _ qq18 _ _ (@Tropic.X.D.lack qq7 qq18 _ qq14 _
     (Tropic.X.NF.atom qq7 qq14) qq129) qq71) qq80 qq82) (Tropic.X.NF.atom qq7 qq18) qq84 :); have qq131 := (Tropic.Step.sign_zero qq7 qq18 (trop_hnatCast (EjN 9)) qq130 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq122) qq125 qq131 :)
   have qq138 := fun (qq134 : Tropic.Promo qq7 true qq14 qq20) => have qq135 := (Tropic.Step.cmp_link _ qq39 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_z _ _ _ _ qq48) :); have qq136 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 8 qq20 17 rfl rfl) _ _ qq33 qq89 qq135 _ (@Tropic.Mag.plus qq7 _ qq15 _ (@Tropic.Mag.strong qq7 _ qq15 _ qq9 _ qq33 qq14 _ qq49 qq48 qq11) _ (@Tropic.Mag.weak qq7 _ qq15 qq39 qq14 _ qq49 qq20 _
     (@Tropic.spot_intro qq7 _ 8 qq20 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.twoMark qq7 qq15))) (@Tropic.checked qq7 _ _ 17 rfl rfl) :); have qq137 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq56 qq62) qq136 :); (Tropic.Mag.finish _ _ qq137 :)
   let qq139 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq140 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq139)
   have qq141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq142 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq141 qq73
   have qq143 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq18 qq19) (Tropic.X.NF.atom qq7 qq18) (Tropic.X.NF.atom qq7 qq19) qq142
   have qq144 := Tropic.X.D.lack qq7 qq14 true qq20 qq140 qq143 qq138
   have qq145 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq78 qq141 qq77
   have qq146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq69)
   have qq147 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq84 qq146
   let qq148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq139
   have qq149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq69) qq148
   have qq150 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq147 qq149
   have qq151 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq144 qq145) (Tropic.X.D.good _ _ qq14 _ _ _ qq75 qq104) qq150
   have qq153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq154 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq69)
   have qq155 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq141 qq154
   have qq159 := fun (qq128 : ¬Tropic.Cmp qq7 qq39 qq14 qq19) => have qq152 := (Tropic.X.D.small qq7 true qq14 true qq19 qq148 (Tropic.X.NF.atom qq7 qq19) qq128 :); have qq156 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ qq152 qq153) qq151 qq155 :); have qq157 := (Tropic.X.D.doneNeg _ _ _ _ _ qq156 (Tropic.X.NF.atom qq7 qq14) qq72 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq133) qq157 :)
   have qq160 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq159) (Tropic.Step.cmp_z _ _ _ _ qq48)
   let qq163 := Tropic.Op.sub qq7 qq25 qq92
   have qq166 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq167 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) _ (Tropic.Op.subRow qq7 qq25 qq92) (Tropic.X.NF.atom qq7 qq25) (@Eq.refl (Hy ℝ) qq92) qq166
   have qq172 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq173 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq174 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq172 qq173
   have qq175 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq3 qq4) (Tropic.X.NF.atom qq7 qq3) (Tropic.X.NF.atom qq7 qq4) qq174
   have qq176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq177 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq178 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq176 qq177
   have qq179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq180 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq178 qq179 qq166
   have qq181 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq25 qq24) (Tropic.X.NF.atom qq7 qq25) qq175 qq180
   have qq186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq187 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq176 qq186 qq77
   have qq188 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq187 qq179 qq77
   let qq190 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq191 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq192 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq176 qq191
   have qq193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq4 qq3) (Tropic.X.NF.atom qq7 qq4) (Tropic.X.NF.atom qq7 qq3) qq192
   have qq195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq196 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq197 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq195 qq196
   have qq198 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq199 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq197 qq172 qq198
   have qq200 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq208 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) qq139
   have qq209 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq3 _ _ _ 1 qq208
   have qq210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq209 rfl
   have qq211 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) qq4 _ _ _ 1 qq208
   have qq212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq211 rfl
   have qq213 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 qq139))
   have qq214 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq210 qq212 qq213
   have qq215 := Tropic.X.NF.mul qq7 qq19 qq26 qq27 qq148 qq190 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 qq139))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139))) rfl (Tropic.X.NF.atom qq7 qq19) qq193 qq214
   have qq216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 qq139) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq218 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq219 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq217 qq218
   have qq220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x (EjN 9)))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
   have qq221 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq219 qq220
   have qq222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val
     (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x (EjN 9)))) 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq223 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq216 qq221 qq222
   have qq224 := Tropic.Op.subRow qq7 (Scale.R.val (Sector.mass (x (EjN 9))) - Scale.R.val (Sector.mass (x 0))) qq27
   have qq225 := Tropic.Op.subRow qq7 (Scale.R.val (Sector.mass (x (EjN 9)))) (Scale.R.val (Sector.mass (x 0)))
   have qq226 := Tropic.X.NF.atom qq7 (Scale.R.val (Sector.mass (x (EjN 9))))
   have qq227 := Tropic.X.NF.atom qq7 (Scale.R.val (Sector.mass (x 0)))
   have qq228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq229 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x (EjN 9)))) 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq230 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq228 qq229
   have qq231 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq225 qq226 qq227 qq230
   have qq232 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq224 qq231 qq215 qq223
   have qq233 := @Iff.mp (Scale.R.val (Sector.mass (x (EjN 9)) - Sector.mass (x 0)) ≤ Scale.R.val (Scale.res z.G qq18 * (Sector.mass (x (k + 1)) - Sector.mass (x k)))) (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Scale.R.val (Sector.mass
     (x (EjN 9))) - Scale.R.val (Sector.mass (x 0))) qq27)) (@Tropic.Op.leSub qq7 _ qq27) (@Iff.mp _ _ (@RTrop.le _ _ _) b)
   have qq234 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq217 qq228 qq77
   have qq235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x (EjN 9)))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq236 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq234 qq235 qq77
   have qq237 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq216 qq236 qq77
   have qq238 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq27 _ _ _ qq232 qq233) qq237
   have qq239 := Tropic.X.D.good qq7 true qq27 false (Scale.R.val (Sector.mass (x (EjN 9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x
     (EjN 9)))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) qq226 (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.mass_nonneg _ _ _ _ _))
   have qq240 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq241 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq235 qq240
   have qq242 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 qq139)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7)
     (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))))
   have qq243 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq241 qq242
   have qq245 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq13)
   have qq246 := Tropic.Mag.marked _ _ _ _ _ qq29 (Tropic.Mag.rightMark _ _ _ _ qq245)
   have qq247 := Tropic.Mag.plus _ _ _ _ qq246 _ (@Tropic.Mag.weak qq7 _ qq13 qq39 _ _ qq34 _ _ qq29 (@Tropic.Step.cost_lb qq7 _) (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.twoMark qq7 qq13))
   have qq248 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ qq247
   have qq249 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq10 qq11 _ qq248 qq35
   have qq250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ (@Tropic.Mag.plus qq7 _ qq13 _ (@Tropic.Mag.marked qq7 _ qq13 _ _ qq41 (@Tropic.Mag.rightMark qq7 qq13 qq12 _
     (Tropic.Mag.rootMark qq7 qq13))) _ (@Tropic.Mag.weak qq7 _ qq13 qq39 _ _ qq40 _ _ qq41 (Tropic.Step.cost_lb qq7 (Ej 8)) (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.twoMark qq7 qq13)))
   have qq251 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq40 qq38 qq11 _ qq250 qq45
   have qq253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 _ qq12 _ _ qq29 (@Tropic.Mag.rightMark qq7 qq12 qq8 _ (@Tropic.Mag.rootMark qq7 qq12))) _ (@Tropic.Mag.weak qq7 _ qq12 qq39 _ _ qq34 _ _ qq29 (@Tropic.Step.cost_lb qq7 _)
     (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.twoMark qq7 qq12))
   have qq254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq12 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ qq253
   have qq255 := Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq10 qq11 _ qq254 qq35
   have qq258 := fun (qq256 : Tropic.Good qq7 false false qq22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq256)
   have qq265 := fun (qq252 : Tropic.Cmp qq7 qq39 qq22 qq9) => have qq259 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 11 qq22 17 rfl rfl) _ _ qq33 qq252 qq258 (Tropic.Mag.twoMark qq7 qq12) :);
     have qq260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq12 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq33))) _ qq259 :); have qq261 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 11 qq22 17 rfl rfl) _ qq260 (@Tropic.checked qq7 _ _ 17 rfl rfl) :); have qq262 := (Tropic.Mag.weak _ _ _ _ _ _ qq40 _ _ qq33 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq38) qq261 :);
     have qq263 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq40 qq38 qq11 _ qq262 (@Tropic.checked qq7 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq255 qq263) :)
   have qq266 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 11 qq22 17 rfl rfl
   have qq267 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 12 (Scale.v activateScale) 17 rfl rfl
   have qq268 := Tropic.Mag.weak _ _ _ qq39 _ _ qq266 _ _ qq267 (Tropic.Step.cost_ub _ _ qq265) qq258 (Tropic.Mag.twoMark qq7 qq13)
   have qq269 := Tropic.Mag.plus _ _ _ _ qq268 _ (@Tropic.Mag.weak qq7 _ qq13 _ _ _ qq267 qq9 _ qq33 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link qq7 qq39 qq22 _ (Tropic.Step.cost_ub _ _ qq265) qq258)
     (@Tropic.Mag.rightMark qq7 qq13 qq12 _ (Tropic.Mag.rootMark qq7 qq13)))
   have qq270 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq33))) _ qq269
   have qq271 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 11 qq22 17 rfl rfl) _ qq270 (@Tropic.checked qq7 _ _ 17 rfl rfl)
   have qq274 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 16 qq19 17 rfl rfl
   have qq275 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 17 qq26 17 rfl rfl
   have qq276 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 18 qq27 17 rfl rfl
   have qq282 := fun (qq280 : Tropic.Good qq7 false false qq28) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) qq28) (¬Tropic.Good qq7 true true qq28) (Tropic.Op.ltNot qq7 qq92 qq28) (@Iff.mp _ _ (@RTrop.lt _ _ _)
     (@And.left _ _ (@tape_size z qqi1 m p))) (Tropic.Step.of_zero qq7 qq28 true qq280)
   have qq286 := fun (qq284 : Tropic.Good qq7 false false qq23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq284)
   have qq292 := fun (qq283 : Tropic.Cmp qq7 qq39 qq23 qq9) => have qq287 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 13 qq23 17 rfl rfl) _ _ qq33 qq283 qq286 (Tropic.Mag.twoMark qq7 qq8) :);
     have qq288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq8 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq33))) _ qq287 :); have qq289 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 13 qq23 17 rfl rfl) _ qq288 (@Tropic.checked qq7 _ _ 17 rfl rfl) :); have qq290 := (Tropic.Mag.weak _ _ _ _ _ _ qq34 _ _ qq33 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq10) qq289 :);
     have qq291 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq34 qq10 qq11 _ qq290 (@Tropic.checked qq7 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq291 :)
   have qq293 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 13 qq23 17 rfl rfl
   have qq294 := Tropic.spot_intro qq7 ({ base := 17, env := Tropic.fork qq7 9 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => Ej 5) (Tropic.fork qq7 2 (fun h => Tropic.Step.cost qq7 (Ej 5))
                                            (Tropic.fork qq7 3 (fun h => Ej 8) fun h => Tropic.Step.cost qq7 (Ej 8)))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq14) fun h => Tropic.Step.cost qq7 qq14) (Tropic.fork qq7 7 (fun h =>
                                            Ej 50) (Tropic.fork qq7 8 (fun h => qq20) fun h => qq21)))) (Tropic.fork qq7 14 (Tropic.fork qq7 11 (Tropic.fork qq7 10 (fun h => qq18) fun h => qq22) (Tropic.fork qq7 12 (fun h =>
     Scale.v activateScale) (Tropic.fork qq7 13 (fun h => qq23) fun h => Scale.v compileScale))) (Tropic.fork qq7 16 (Tropic.fork qq7 15 (fun h => qq25) fun h => qq19) (Tropic.fork qq7 17 (fun h => qq26) (Tropic.fork qq7 18 (fun h => qq27)
     fun h => qq28)))) }) 14 (Scale.v compileScale) 17 rfl rfl
   have qq295 := Tropic.Mag.weak _ _ _ qq39 _ _ qq293 _ _ qq294 (Tropic.Step.cost_ub _ _ qq292) qq286 (Tropic.Mag.twoMark qq7 qq13)
   have qq296 := Tropic.Mag.plus _ _ _ _ qq295 _ (@Tropic.Mag.weak qq7 _ qq13 _ _ _ qq294 qq9 _ qq33 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link qq7 qq39 qq23 _ (Tropic.Step.cost_ub _ _ qq292) qq286)
     (Tropic.Mag.rightMark _ _ _ _ qq245))
   have qq297 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.negUnit qq7 _ _ (@Tropic.Mag.ofOne qq7 _ _ qq33))) _ qq296
   have qq298 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 13 qq23 17 rfl rfl) _ qq297 (@Tropic.checked qq7 _ _ 17 rfl rfl)
   have qq299 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 19 qq28 17 rfl rfl) _ _ qq33 (@And.left _ _ (@And.right _ _ (@tape_size z qqi1 m p))) qq282 qq298
   have qq306 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   have qq307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq306 (@Eq.refl Bool true)
   have qq308 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq309 := Tropic.Op.subRow qq7 (Scale.R.val (Sector.mass (x 0))) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) qq28)
   have qq310 := Tropic.Op.scaleMul qq7 2 qq28 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) qq28) 1 2 rfl (Tropic.Op.castRow qq7 2)
   have qq311 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq306 rfl
   have qq312 := Tropic.X.NF.scale qq7 qq28 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) qq28) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq7) qq28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7)))) 0 2 1 0 (@Eq.refl Bool true) qq310 (Tropic.X.NF.atom qq7 qq28) qq311
   have qq313 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq314 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq315 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq313 qq314
   have qq316 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq309 qq227 qq312 qq315
   have qq317 := @Iff.mp (Scale.R.val (Sector.mass (x 0)) ≤ Scale.R.val (2 * dim p.V)) (@Tropic.Good qq7 true true (@Tropic.Op.sub qq7 (Scale.R.val (Sector.mass (x 0))) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (@Scale.R.val z.G 2) qq28))) (@Tropic.Op.leSub qq7 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.mass_le _ _ _ _ _))
   have qq318 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq319 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq318 qq313 qq77
   have qq320 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq27 _ _ _ qq316 qq317) qq319
   have qq321 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) (Scale.R.val (Sector.mass (x 0))) 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))))
   have qq322 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq313 qq321
   have qq324 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139))
   have qq325 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq318 qq324
   have qq326 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq4 1 qq139)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 qq139))
   have qq327 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq325 qq326
   have qq338 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq141 qq81
   have qq345 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq122) qq125
   have qq346 := Tropic.Mag.strong _ _ qq15 _ _ _ qq33 _ _ (@Tropic.spot_intro qq7 _ 9 qq21 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) qq11
   have qq350 := fun (qq1 : ¬AlmostLE (Scale.v activateScale) qq3 qq4) => have qq165 := (fun (qq164 : ¬Tropic.Cmp qq7 (Scale.v activateScale) qq9 qq25) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq164) :); have qq170 := (fun
     (qq162 : ¬Tropic.Cmp qq7 qq39 qq25 qq163) => have qq168 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq167 qq162) (Tropic.X.NF.atom qq7 qq25) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq165) qq11 qq168 :) :); have qq171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq165) qq11 :); have qq184 := (fun (qq182 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq25 qq24)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq170) qq171 (Tropic.Op.maxComp qq7 qq24 qq92 qq182) :); have qq185 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq184) :);
     have qq189 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq25 _ _ _ qq181 qq185) qq188 :); have qq206 := (fun (qq161 : ¬Tropic.Promo qq7 false qq25 qq26) =>
     have qq194 := (Tropic.X.D.lack qq7 qq25 false qq26 qq190 qq193 qq161 :); have qq201 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq189 qq194 qq199) (Tropic.X.NF.atom qq7 qq25) qq200 :);
     have qq202 := (Tropic.X.D.good _ _ qq163 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (Tropic.X.NF.atom qq7 qq25) qq201 :); have qq203 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq202 qq186) qq167 qq200 :); have qq204 := (Tropic.Step.sign_zero _ qq163 (Tropic.Op.maxY qq7 qq24 qq92) qq203 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq170) qq171 qq204 :) :); have qq207 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq206) :); have qq272 := (Tropic.Mag.weak _ _ _ _ _ _ qq33 _ _
     (@Tropic.spot_intro qq7 _ 15 qq25 17 rfl rfl) (Classical.byContradiction qq165) qq11 qq271 :); have qq273 := (Tropic.Step.prod_nz qq7 qq19 qq26 qq27 rfl qq160 (Tropic.Step.cmp_link _ qq39 _ _ qq207 qq171) :);
     have qq277 := (Tropic.Mag.ofMul _ _ _ _ qq274 _ _ qq275 _ _ qq276 (@Eq.refl (Hy ℝ) qq27) qq273 :); have qq278 := (Tropic.Mag.ofUnit _ _ qq13 _ (Tropic.Mag.negUnit _ _ _ qq277) :); have qq279 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq7 _ qq13 _ (@Tropic.Mag.ofOne qq7 _ _ qq33)) _ (Tropic.Mag.plus _ _ _ _ qq272 _ qq278) :); have qq300 := (Tropic.Mag.plus _ _ _ _ qq299 _ (@Tropic.Mag.weak qq7 _ qq13 qq39 qq25 _
     (@Tropic.spot_intro qq7 _ 15 qq25 17 rfl rfl) qq26 _ qq275 qq207 qq171 (Tropic.Mag.twoMark qq7 qq13)) :); have qq304 := (fun (qq244 : Tropic.Cmp qq7 qq39 qq27 qq28) => have qq301 := (Tropic.Mag.plus _ _ _ _ qq300 _
     (@Tropic.Mag.plus qq7 _ qq13 _ (@Tropic.Mag.weak qq7 _ qq13 qq39 qq14 _ qq49 qq19 _ qq274 (Classical.byContradiction qq159) (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.twoMark qq7 qq13)) _
     (@Tropic.Mag.weak qq7 _ qq13 qq39 qq27 _ qq276 qq28 _ (@Tropic.spot_intro qq7 _ 19 qq28 17 rfl rfl) qq244 qq273 (Tropic.Mag.twoMark qq7 qq13))) :); have qq302 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq33 _ _ qq49 qq48 qq11 _
     (Tropic.Mag.plus _ _ _ _ qq279 _ qq301) (@Tropic.checked qq7 _ _ 17 rfl rfl) :); have qq303 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq249 qq251) qq302 :); (Tropic.Mag.finish _ _ qq303 :) :);
     have qq305 := (Tropic.X.D.small qq7 true qq27 true qq28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))))
     (Tropic.X.NF.atom qq7 qq28) qq304 :); have qq323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq305 qq307) qq320 qq322 :); have qq328 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ qq239 qq238 qq243) qq323 qq327 :); have qq329 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq206) :); have qq333 := (fun (qq127 : Tropic.Good qq7 true false qq19) =>
     have qq330 := (Tropic.Step.prod_sign qq7 qq19 qq26 qq27 rfl false true qq127 (Tropic.Step.sign_cover _ _ qq329) :); have qq331 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ qq328 qq215) qq330 :);
     (Tropic.Step.prod_nz qq7 qq19 qq26 qq27 rfl qq160 (Tropic.Step.cmp_link _ qq39 _ _ qq207 qq171) qq331 :) :); have qq335 := (fun (qq126 : Tropic.Promo qq7 true qq18 qq19) => Tropic.Step.promo_sign _ _ _ _ qq126
     (Tropic.Step.sign_cover _ _ qq333) :); have qq336 := (Tropic.X.D.lack qq7 qq18 true qq19 qq148 (Tropic.X.NF.atom qq7 qq19) qq335 :); have qq343 := (fun (qq90 : ¬Tropic.Promo qq7 true qq18 qq20) =>
     have qq337 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq143 qq90) qq145 :); have qq339 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq336 qq153) qq337 qq338 :);
     have qq340 := (Tropic.X.D.doneNeg _ _ _ _ _ qq339 (Tropic.X.NF.atom qq7 qq18) qq84 :); have qq341 := (Tropic.Step.sign_zero qq7 qq18 (trop_hnatCast (EjN 9)) qq340 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq122) qq125 qq341 :) :); have qq344 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq343) :); have qq347 := (Tropic.Mag.plus _ _ _ _ qq346 _ (@Tropic.Mag.plus qq7 _ qq15 _
     (@Tropic.Mag.weak qq7 _ qq15 qq39 qq18 _ (@Tropic.spot_intro qq7 _ 10 qq18 17 rfl rfl) qq20 _ (@Tropic.spot_intro qq7 _ 8 qq20 17 rfl rfl) qq344 qq345 (Tropic.Mag.twoMark qq7 qq15)) _ (@Tropic.Mag.weak qq7 _ qq15 qq39 qq21 _
     (@Tropic.spot_intro qq7 _ 9 qq21 17 rfl rfl) qq18 _ (@Tropic.spot_intro qq7 _ 10 qq18 17 rfl rfl) (Classical.byContradiction qq122) qq125 (Tropic.Mag.twoMark qq7 qq15))) :); have qq348 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 8 qq20 17 rfl rfl) _ _ qq33 qq89 (Tropic.Step.cmp_link _ qq39 _ _ qq344 qq345) _ qq347 (@Tropic.checked qq7 _ _ 17 rfl (@Eq.refl Bool true)) :); have qq349 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq56 qq62) qq348 :); (Tropic.Mag.finish _ _ qq349 :)
   exact Classical.byContradiction qq350)

/-- In each noninitial coarse block, anchor a peak via a minimal mass drop
  step on fine schedule. -/
theorem itinerary :
    ∃ (k : ℕˢ → ℕˢ) (x : ℕˢ → p.V.Sector), Legal k ∧ Legal x ∧ k 0 = 0 ∧ x 0 = ⊤ ∧
      ∀ j ≤ EjN 6, d.Anchored (tick z j (k j)) (x j) := by
  classical
  obtain ⟨y,ly,e⟩ := schedule d
  have := Scale.Small.testable z.G Coarse
  have := Scale.Small.testable z.G Link
  obtain ⟨m,lm,opt⟩ := Legal.choose_min
    (f := fun (i : Coarse) (l : Link) =>
      (y (hval i) (hval l)).mass - (y (hval i)
        (hval l+1)).mass) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Sector.legal_mass J_1) (legal_auto p.V J_1)) (Plot.app (Plot.app (ly J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 6 + 1)) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9)) J_1) a_1))))) (Plot.app (Plot.app (Sector.legal_mass J_1) (legal_auto p.V J_1)) (Plot.app (Plot.app (ly J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 6 + 1)) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9)) J_1) a_1))) (legal_auto 1 J_1)))))) (by exact fun I => plot_fun fun J r x a => legal_auto Link J)
  let k j := hval (m (roll _ j))
  have lk : Legal k := by unfold k; (set_option backward.isDefEq.respectTransparency false in
                                     let q7 := EjN 6
                                     have q9 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                     exact fun (q1 : Probe) => have q33 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q8 := (fun (q6 : NSA.Obj.El q2.obj) =>
                                       @hval._proof_1 (EjN 9) (m (roll q7 (q4 q6))) :); have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN 9)) q2 :); have q28 := (fun
                                       (q11 : NSA.Obj.El q2.obj) => have q27 := (fun (q12 : ShelfModel.Stage) => have q25 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 (q4 q11) q13) => have q23 := (fun (q15 : ShelfModel.Sample → ℕ)
                                       (q16 : Rep q12 q7 q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q7 1) _ (@Transfer.Prog.models_push q12 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q12
                                       (PUnit.{1}) _ _ _ q7 _ q15 (@Transfer.Prog.models_empty q12) q16) (@Transfer.tr_std q12 ℕ _)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q7 + 1) _ (fun i => q15 i + 1)
                                       (@Transfer.Prog.models_empty q12) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q15
                                       (@Transfer.Prog.models_empty q12) q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 q11) _ q13 q20 q14 :); have q22 := (@Transfer.Prog.fits q12
                                       ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, roll._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) (q4 q11)) (HFin (q7 + 1)) (fun i => ⟨⟨PUnit.unit, q15 i⟩, q13 i⟩) q21 q19 :); (Transfer.doneBase q12 _ q22 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q25 :) :); (Transfer.doneClose _ _ q27 :) :);
                                       have q29 := (@legal_auto _ _ _ q9 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) q2 :); have q30 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 (Transfer.Prog.plot_push _
                                       (fun ρ => ℕ) q29 q5) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ (lm q2) (fun i => roll q7 (q4 i)) q30 :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q10 q31 :);
                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q32 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => NSA.Obj.El (fixed ℕ)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                              instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawElInternalSpaceDyn (fixed ℕ)) (fun i j => hval (m (roll q7 j))) q33 :))
  refine ⟨fun j => if j = 0 then 0 else k j + 1,
    fun j => if j = 0 then ⊤ else y j (k j + 1),by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed ℕ) J)) a) (legal_auto 0 J)) (legal_auto 0 J) (Transfer.Prog.plot_read
                                                     ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
                                                     (legal_auto Transfer.Prog.empty J) (Plot.app (lk J) a)) (legal_auto 1 J))),by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J)
                                                                                                                                     (legal_auto (fixed ℕ) J)) a) (legal_auto 0 J)) (legal_auto ⊤ J) (Plot.app (Plot.app (ly J) a)
                                                                                                                                     (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2)
                                                                                                                                     (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
                                                                                                                                     (legal_auto Transfer.Prog.empty J) (Plot.app (lk J) a)) (legal_auto 1 J)))),by simp,by simp,fun j hj => ?_⟩
  dsimp only
  split
  · subst j; rw [tick_zero]; exact d.anchor_zero
  · have hk : k j < EjN 9 := by
      unfold k
      generalize m _ = i
      (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val < capture from (by
          set_option backward.isDefEq.respectTransparency false in
          have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 9) q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin
            (EjN 9)) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (EjN 9) i) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val)
            (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Link _ _
            (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
          exact Transfer.doneClose _ _ q20); clear i; intro capture i); exact i.isLt
    have g : k j + 1 ≤ EjN 9 := by generalize k j = c at *; (suffices q0 : ∀ (c capture : ℕ), c < capture → c + 1 ≤ capture from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 c q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ c _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (EjN 9) q4) => have q7 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℕ) (fixed ℕ) _ (EjN 9) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1)
                                                                  (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ c _ (fun i => q2 (q9.run i))
                                                                  (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11
                                                                  (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat c 1) _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℕ) (fixed ℕ) _ (c + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ (EjN 9) _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun
                                                                  (q17 : ShelfModel.Sample) => q0 _ _ (q10 q17) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ hk _ q8 q20 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                                                exact Transfer.doneClose _ _ q25); clear c hk; intro c capture hk); exact hk
    exact (e j hj _ g).anchor (e j hj _ hk.le)
      (inner z j hk).1 (inner z j hk).2
      (quiet (by exact fun I => Plot.app (ly I) (legal_auto j I)) (k j) (by simpa only [hval_roll hj] using opt (roll _ j)))

end Mesh
open Mesh

/-- Band selection by robust markers and credit drop. -/
theorem band : Nonempty d.Band := by
  obtain ⟨k,x,lk,lx,i,g,a⟩ := itinerary d
  exact d.chain (lt_ := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_tick z J) a) (Plot.app (lk J) a)) (lx := by exact fun I => lx I) (fun j => tick z j (k j)) x a
    ⟨by rw [i,tick_zero],g⟩ (fun _ _ => tick_bounds ..)
    (fun _ h => outer z h ..) (late ..)
