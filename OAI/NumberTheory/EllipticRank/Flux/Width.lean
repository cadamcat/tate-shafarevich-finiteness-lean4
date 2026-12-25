-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.StratumOps

public import OAI.NumberTheory.RankCircuits.HX.DimPi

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

namespace Band
variable {d} (b : d.Band)

/-- XTR normalization. -/
def unit := b.step / 2
theorem unit_pos : 0 < b.unit := by unfold unit; (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q3 := step b / 2
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.zero q5
                                                  let q7 := Scale.R.val (step b)
                                                  let q8 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q7 (@Scale.R.val z.G 2)
                                                  have q11 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
                                                  have q12 := Tropic.Op.flipMul q5 q7 (Tropic.Op.inv q5 2) q8 (Tropic.Op.divRow q5 q7 2)
                                                  have q13 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                                  let q14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                  have q15 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q14
                                                  have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q15 rfl
                                                  have q17 := Tropic.X.NF.scale q5 q7 q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) q14) 1 1 0 1 rfl
                                                    (Tropic.Op.scaleMul _ _ _ _ _ _ q12 q13) (Tropic.X.NF.atom q5 q7) q16
                                                  have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q15 rfl
                                                  have q22 := fun (q10 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7 q8) => have q18 := (Tropic.X.D.small q5 false q7 false q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                    (⟨1, 0, 1⟩) q14) q17 q10 :); have q20 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q18 q19) (Tropic.X.NF.atom q5 q7) :);
                                                    (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) q11 (Tropic.Step.of_zero q5 q7 true q20) :)
                                                  have q25 := fun (q23 : Tropic.Good q5 false false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) q11
                                                    (Tropic.Step.of_zero q5 q7 true q23)
                                                  have q28 := fun (q26 : ¬Tropic.Good q5 true false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) q11
                                                    (Tropic.Step.sign_cover _ _ q26)
                                                  have q29 := Tropic.X.D.good q5 true q8 false q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14) (Tropic.X.NF.atom q5 q7) (Classical.byContradiction q28)
                                                  have q30 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q29 q16) q17
                                                  have q32 := fun (q9 : Tropic.Good q5 true true q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 (Tropic.Step.sign_zero _ _ q30 q9)
                                                  have q33 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val q3)) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q6 q8) q32
                                                  have q34 := fun (q1 : ¬0 < q3) => q1 (Iff.mpr (@RTrop.lt z.G 0 q3) q33)
                                                  exact Classical.byContradiction q34)

theorem mass_pow (x : p.V.Sector) :
    (x.pow I).mass = z.G.res (hcard I) * x.mass := by
  exact of_eq_true
          (Eq.trans
            (congr (f₁ := Eq (Sector.mass (X := pow p.V I) (Sector.pow x I))) (f₂ :=
              Eq (Scale.res z.G ↑(hcard I) * Sub.dim x.lo + Scale.res z.G ↑(hcard I) * Sub.dim x.hi))
              (congrArg Eq
                (congr
                  (congrArg HAdd.hAdd
                    (Eq.trans
                      (Sub.dim_pi (fun x_1 => x.lo)
                        (id fun I_1 =>
                          plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj m.C) fun J r x a =>
                            legal_auto p.V J)
                        (id fun I_1 =>
                          plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Sub p.V)
                            fun J r x_1 a => legal_auto x.lo J))
                      (Scale.sum_const (Sub.dim x.lo))))
                  (Eq.trans
                    (Sub.dim_pi (fun x_1 => x.hi)
                      (id fun I_1 =>
                        plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj m.C) fun J r x a =>
                          legal_auto p.V J)
                      (id fun I_1 =>
                        plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Sub p.V) fun J r x_1 a =>
                          legal_auto x.hi J))
                    (Scale.sum_const (Sub.dim x.hi)))))
              (mul_add (Scale.res z.G ↑(hcard I)) (Sub.dim x.lo) (Sub.dim x.hi)))
            (eq_self (Scale.res z.G ↑(hcard I) * Sub.dim x.lo + Scale.res z.G ↑(hcard I) * Sub.dim x.hi)))

set_option maxHeartbeats 4000000 in
theorem bound :
    ((b.n.pow I).lo.leak (b.s.pow I).hi) / b.unit ≤ 16*z.G.res (hcard I) := by
  let n := b.n.pow I
  let s := b.s.pow I
  have m : n.lo.leak s.hi ≤ n.totalLeak s := by
    rw [← Sector.through_dim]; exact s.through_bound n
  have h : b.n.mass - b.s.mass ≤ 16*b.unit := by
    unfold unit
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := Input.instLightGMarks z
     let q3 := Sector.mass b.n - Sector.mass b.s
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := step b / 2
     have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.one q9
     have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 5) q10) (@Iff.refl _) q7
     have q12 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q13 := Ej 6
     have q14 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) (Ej 5)) q13) (Ej 14)) (Scale.v z.G))
     have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
     have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
     let q17 := Scale.R.val (Scale.res z.G q13)
     let q18 := q13 - q17
     let q19 := Q 510000000
     let q20 := Tropic.Step.cost q9 q19
     have q21 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 2 (Tropic.Step.cost q9 (Ej 5)) 9 rfl rfl
     have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q21 q16) _ (@Tropic.Mag.weak q9 _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 _ 9 rfl rfl) _ _ q21 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q11)
       (@Tropic.Mag.twoMark q9 _))
     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q10 9 rfl rfl))) _ q22
     have q24 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 0 q10 9 rfl rfl
     have q25 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 1 (Ej 5) 9 rfl rfl
     have q26 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                        Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
     have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q11 q12 _ q23 q26
     have q28 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
     have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 5) q13 q10) (@Iff.refl _) q28
     let q30 := Tropic.Step.two q9
     have q31 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 3 q13 9 rfl rfl
     have q32 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 4 (Tropic.Step.cost q9 q13) 9 rfl rfl
     have q33 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) (Ej 5)) q13) (Ej 14)) (Scale.v z.G))
     have q34 := Tropic.Mag.weak _ _ _ q30 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q29) q33
     have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q13 _ (@Tropic.spot_intro q9 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q13 q15)) _ q34
     have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q24)) _ q35
     have q37 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                        Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q31 q29 q12 _ q36 q37
     have q39 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 14 rfl)
     have q40 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Ej 14) q10) (@Iff.refl _) q39
     have q41 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 5 (Ej 14) 9 rfl rfl
     have q42 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 6 (Tropic.Step.cost q9 (Ej 14)) 9 rfl rfl
     have q43 := Tropic.Mag.weak _ _ _ q30 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q9 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q40) q33
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ _ _ (@Tropic.spot_intro q9 _ 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14))) _ q43
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q24)) _ q44
     have q46 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                        Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))))) 9 rfl rfl
     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q41 q40 q12 _ q45 q46
     have q48 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q38) q47
     have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
     have q50 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 14) (Ej 50) q10) (@Iff.refl _) q49
     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 7 _ 9 rfl rfl) _ _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.rightMark q9 _ _ _ q14)
     have q52 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                           Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 7 (Ej 50) 9 rfl rfl
     have q53 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                        Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) 9 rfl rfl
     have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q52 q50 q12 _ q51 q53
     have q57 := fun (q55 : ¬Tropic.Cmp q9 (Scale.v z.G) q13 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q54) (@Tropic.Mag.forceOut q9 _ _ _ q10 _ q24 q13 _ q31 q55 q12 _ q36 q37))
     have q58 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q57)
     have q59 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q10 q18) (@Iff.refl _) q58
     let q61 := Tropic.Step.zero q9
     have q64 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
     let q65 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 40) (Scale.R.val (tier z 6))
     let q66 := Scale.R.val (dim p.V)
     let q67 := q66 / Scale.R.val (40 * tier z 6)
     let q68 := Tropic.Op.inv q9 q65
     have q69 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q70 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q66 _ _ _ 1 q69
     have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
     have q72 := Tropic.X.NF.mul _ q66 _ q67 _ _ _ (Tropic.Op.divRow q9 q66 q65) (Tropic.X.NF.atom q9 q66) (Tropic.X.NF.atom q9 q68) q71
     have q75 := fun (q73 : ¬Tropic.Good q9 true false q66) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q66) (¬Tropic.Good q9 true true q66) (Tropic.Op.ltNot q9 q61 q66) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
       (@tape_size z qi1 qi2 p))) (Tropic.Step.sign_cover _ _ q73)
     let q77 := Scale.R.val (Sector.mass b.n) - Scale.R.val (Sector.mass b.s)
     let q78 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 16) (Scale.R.val q6)
     let q79 := Tropic.Op.sub q9 q77 q78
     let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9))))
     have q81 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q81 (@Eq.refl Bool true)
     have q84 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q85 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val z.G 8)
     let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Sector.mass b.s)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q87 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Sector.mass b.n)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 7⟩) q86
     let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 7⟩) q87
     let q90 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q88 q89
     have q91 := Tropic.Op.flipMul q9 q77 (Tropic.Op.inv q9 8) q85 (Tropic.Op.divRow q9 q77 8)
     have q92 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 8)
     have q93 := Tropic.Op.subRow q9 (Scale.R.val (Sector.mass b.n)) (Scale.R.val (Sector.mass b.s))
     have q94 := Tropic.X.NF.atom q9 (Scale.R.val (Sector.mass b.n))
     have q95 := Tropic.X.NF.atom q9 (Scale.R.val (Sector.mass b.s))
     have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q87)
     have q98 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q96 q97
     have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q86
     have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) q99 rfl
     have q101 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q87
     have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) q101 rfl
     have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q88 q89
     have q104 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q100 q102 q103
     have q105 := Tropic.X.NF.scale q9 q77 q85 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q86) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q87)) q90 7 1 0 7
       (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q91 q92) (Tropic.X.NF.sub _ _ _ _ _ _ _ q93 q94 q95 q98) q104
     have q106 := @Eq.refl (Hy ℝ) (Scale.R.val (q3 / 8) + Scale.R.val (dim p.V / (40 * tier z 6)))
     have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q89 q80
     have q108 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q88 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q89 q80)
     have q109 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q107 q108
     have q110 := Tropic.X.NF.add q9 q85 q67 (Scale.R.val (q3 / 8) + Scale.R.val (dim p.V / (40 * tier z 6))) q90 q80 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q88 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q9) q89 q80)) q106 q105 q72 q109
     let q111 := Scale.R.val (step b)
     let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q111 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q80
     have q115 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q113 q114
     have q116 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q115 q107
     have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q116 q108
     have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q9 _ _) q110 (Tropic.X.NF.atom q9 q111) q117
     have q119 := @Iff.mp (Scale.R.val (q3 / 8 + dim p.V / (40 * tier z 6)) ≤ q111) (Tropic.Good q9 true true (Tropic.Op.sub q9 (Scale.R.val (q3 / 8) + Scale.R.val (dim p.V / (40 * tier z 6))) q111)) (@Tropic.Op.leSub q9 _ q111)
       (@Iff.mp _ _ (@RTrop.le _ _ _) (@gain' z qi1 qi2 p d b))
     have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 0⟩) q99 rfl
     have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) q101 rfl
     have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q112
     have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) q122 rfl
     have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q81 rfl
     have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 8, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
     have q126 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q123 q124 q125
     have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q87) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
       (⟨8, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 8, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9))))))
     have q128 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q121 q126 q127
     have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q86) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q87)
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 8, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66
       (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))))
     have q130 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q120 q128 q129
     have q131 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q79 _ _ _ q118 q119) q130
     have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q66 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q68 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9)))) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112)
     have q134 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q132 q133
     have q135 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q87) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112)
     have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q134 q135
     have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q86) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q87)
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112))
     have q138 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q136 q137
     let q139 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q111 (@Scale.R.val z.G 2)
     have q140 := Tropic.Op.scaleMul q9 16 q139 q78 1 16 rfl (Tropic.Op.castRow q9 16)
     have q141 := Tropic.Op.flipMul q9 q111 (Tropic.Op.inv q9 2) q139 (Tropic.Op.divRow q9 q111 2)
     have q142 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
     have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q122 rfl
     have q144 := Tropic.X.NF.scale q9 q111 q139 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 1⟩) q112) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q141 q142)
       (Tropic.X.NF.atom q9 q111) q143
     have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 1⟩) (⟨8, 0, 0⟩) q122 rfl
     have q146 := Tropic.X.NF.scale q9 q139 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 1⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨8, 0, 0⟩) q112) 0 16 15 0 rfl q140 q144 q145
     have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q112 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q148 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q87)
     have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q147 q148
     have q150 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q86) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q87)
     have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q149 q150
     have q152 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q77 q78) (Tropic.X.NF.sub _ _ _ _ _ _ _ q93 q94 q95 q98) q146 q151
     have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q156 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q112 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q155 q156 q154
     have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q153 q157 q154
     let q162 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     have q163 := Tropic.Op.scaleMul q9 40 q17 q65 1 40 rfl (Tropic.Op.castRow q9 40)
     have q164 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q162
     have q165 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q164 rfl
     have q166 := Tropic.X.NF.scale q9 q17 q65 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q162) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨40, 0, 0⟩) q162) 0 40 39 0 rfl q163 (Tropic.X.NF.atom q9 q17) q165
     have q168 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 39⟩) (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) q164 rfl
     have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q174 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q169 q174
     have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q13 q17) (Tropic.X.NF.atom q9 q13) (Tropic.X.NF.atom q9 q17) q175
     have q178 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q178 q169 q154
     have q180 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q181 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q169 q180
     have q183 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Ej 0) q19)) (Tropic.Op.eqSub q9 (Ej 0) q19) (And.left (And.right (Ej_trigger 5)))
     have q184 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q186 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q184 q185
     have q187 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Ej 0) q19) (Tropic.X.NF.atom q9 (Ej 0)) (Tropic.X.NF.atom q9 q19) q186
     have q188 := Tropic.X.D.good _ _ q19 _ _ _ q187 (Tropic.Step.of_zero _ _ false q183)
     have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q190 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q191 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q189 q190
     have q192 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Ej 0) q13) (Tropic.X.NF.atom q9 (Ej 0)) (Tropic.X.NF.atom q9 q13) q191
     have q193 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) q13)) (Tropic.Op.leSub q9 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
     have q194 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q195 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q194 q189 q154
     have q196 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q192 q193) q195
     have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q198 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q194 q197
     have q199 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q200 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q198 q199
     have q201 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q189 q197
     have q209 := fun (q207 : Tropic.Good q9 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 q61 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q19 true q207)
     have q210 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) (Ej 5)) q13) (Ej 14)) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q24))
     have q211 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                            Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 9 q20 9 rfl rfl
     have q212 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) (Ej 5)) q13) (Ej 14)) (Scale.v z.G)) _ _ q211
     have q216 := fun (q214 : Tropic.Good q9 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q214)
     have q222 := Tropic.spot_intro q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                            Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) 10 q19 9 rfl rfl
     have q223 := @Iff.mp _ (¬Tropic.Cmp q9 q30 q19 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q224 := Tropic.checked q9 ({ base := 9, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Ej 5) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 (Ej 5)) (Tropic.fork q9 3 (fun h => q13) fun h =>
                                         Tropic.Step.cost q9 q13))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 14) (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 (Ej 14)) fun h => Ej 50)) (Tropic.fork q9 8 (fun h => q18)
       (Tropic.fork q9 9 (fun h => q20) fun h => q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))))) 9 rfl rfl
     have q226 := fun (q213 : Tropic.Cmp q9 q30 q20 q10) => have q217 := (Tropic.Mag.weak _ _ _ _ _ _ q211 _ _ q24 q213 q216 (Tropic.Mag.rootMark q9 q30) :); have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q30 _
       (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q24))) _ q217 :); have q219 := (Tropic.Mag.forceMark _ _ _ _ _ q211 _ q218 (@Tropic.checked q9 _ _ 9 rfl (@Eq.refl Bool true)) :); have q220 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.marked _ _ _ _ _ q211 q219) _ (@Tropic.Mag.weak q9 _ q30 q30 q19 _ (@Tropic.spot_intro q9 _ 10 q19 9 rfl rfl) q20 _ q211 (@Tropic.Step.cost_lb q9 q19) q209 (Tropic.Mag.rootMark q9 q30)) :);
       have q221 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q30 _ (@Tropic.Mag.ofOne q9 _ _ q24)) _ q220 :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q222 q223 q12 _ q221 q224 :); (Tropic.Mag.finish _ _ q225 :)
     have q227 := Tropic.Mag.weak _ _ _ q30 _ _ q211 _ _ (@Tropic.spot_intro q9 _ 10 q19 9 rfl rfl) (Tropic.Step.cost_ub _ _ q226) q216 q33
     have q232 := fun (q1 : ¬q3 ≤ 16 * q6) => have q161 := (fun (q63 : Tropic.Good q9 true false q65) => have q76 := (Tropic.Step.prod_sign q9 q66 q68 q67 (Tropic.Op.divRow q9 q66 q65) false false (Classical.byContradiction q75)
       (@Iff.mpr _ _ (@Tropic.Step.inv_good q9 q65 q68 rfl _ _) q63) :); have q83 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q79 false _ q80 q72 q76) q82 :); have q159 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q83 q131 q138) q152 q158 :); have q160 := (@Iff.mpr (Scale.R.val q3 ≤ Scale.R.val (16 * q6)) (Tropic.Good q9 true true q79) (@Tropic.Op.leSub q9 _ _) q159 :); (q1 (Iff.mpr (@RTrop.le _ q3 _) q160) :) :);
       have q167 := (Tropic.X.D.good q9 true q17 true q65 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨40, 0, 0⟩) q162) q166 (Tropic.Step.sign_cover _ _ q161) :); have q170 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q167 q168) (Tropic.X.NF.atom q9 q17) q169 :); have q171 := (fun (q62 : Tropic.Promo q9 true q19 q17) => Tropic.Step.promo_sign _ _ _ _ q62 q170 :); have q172 := (Tropic.X.D.lack q9 q19 true q17
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q162) (Tropic.X.NF.atom q9 q17) q171 :); have q205 := (fun (q60 : ¬Tropic.Promo q9 true q19 q18) => have q177 := (Tropic.X.D.lack q9 q19 true q18 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q162)) q176 q60 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q173) (Tropic.X.D.negate _ _ _ _ _ q177 q179) q181 :); have q202 := (Tropic.X.D.plus _ _ _ _ _ _ q182
       (Tropic.X.D.plus _ _ _ _ _ _ q188 q196 q200) q201 :); have q203 := (Tropic.X.D.doneNeg _ _ _ _ _ q202 (Tropic.X.NF.atom q9 q19) q184 :); (@Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 q61 q19) (@And.left _ _
       (@Q_large _)) q203 :) :); have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :); have q228 := (Tropic.Mag.plus _ _ _ _ q227 _ (@Tropic.Mag.weak q9 _ _ q30 q19 _ q222 q18 _
       (@Tropic.spot_intro q9 _ 8 q18 9 rfl rfl) q206 q209 q33) :); have q229 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q212) _ q228 :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 8 q18 9 rfl rfl) _ _ q24 q59 (Tropic.Step.cmp_link _ q30 _ _ q206 q209) _ q229 (@Tropic.checked q9 _ _ 9 rfl (@Eq.refl Bool true)) :); have q231 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q48 q54) q230 :); (Tropic.Mag.finish _ _ q231 :)
     exact Classical.byContradiction q232)
  rw [Sector.totalLeak_sup,sup_eq_left.mpr (Sector.pow_mono b.le)] at m
  have c : n.mass - s.mass ≤ 16*z.G.res (hcard I)*b.unit := by
    unfold n s; rw [mass_pow,mass_pow, ←mul_sub, mul_comm 16, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _ qi2
                                           let q2 : (Hy ℝ) := hnatCast (hcard I)
                                           let q3 := Scale.res z.G q2
                                           have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Ej 5
                                           let q8 := Tropic.Step.one q6
                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q7 q8) (@Iff.refl _) q4
                                           have q10 := Tropic.Step.cmp_link q6 (Scale.v compileScale) q7 q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                           let q11 := Scale.R.val q3
                                           let q12 := q2 - q11
                                           let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q7)) (Tropic.fork q6 3 (fun h =>
                                             Ej 50) (Tropic.fork q6 4 (fun h => q12) fun h => q11)) }
                                           have q14 := Tropic.spot_intro q6 q13 2 (Tropic.Step.cost q6 q7) 7 rfl rfl
                                           have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q7) (Scale.v z.G))
                                           have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                           have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q14 q16) _ (@Tropic.Mag.weak q6 q13 _ _ q7 _ (@Tropic.spot_intro q6 q13 1 q7 7 rfl rfl) _ _ q14 (@Tropic.Step.cost_lb q6 q7)
                                             (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 _))
                                           have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 7 rfl rfl))) _ q17
                                           have q19 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 7 1))))))) 7 rfl rfl
                                           have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q7 7 rfl rfl) q9 q10 _ q18 q19
                                           have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
                                           have q22 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q8) (@Iff.refl _) q21
                                           have q23 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 3 (Ej 50) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q8 7 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q22)
                                             (@Tropic.Mag.rightMark q6 _ _ _ q15)
                                           have q24 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                           have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 (Ej 50) 7 rfl rfl) q22 q10 _ q23 q24
                                           let q27 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                           have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q29
                                           have q31 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q28 q30
                                           have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q11) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q11) q31
                                           have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                             (⟨0, 1, 0⟩) rfl
                                           have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                           have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q28 q34 q35
                                           have q37 := Tropic.X.D.good q6 true q11 false q2 q29 (Tropic.X.NF.atom q6 q2) (trop_hnatCast (hcard I))
                                           have q38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q27)
                                           have q39 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q34 q38
                                           have q52 := fun (q1 : ¬0 ≤ q3) => have q43 := (fun (q26 : ¬Tropic.Promo q6 true q11 q12) => have q33 := (Tropic.X.D.lack q6 q11 true q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
                                             (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q27) q29) q32 q26 :); have q40 := (Tropic.X.D.plus _ _ _ _ _ _ q37 (Tropic.X.D.negate _ _ _ _ _ q33 q36) q39 :);
                                             have q41 := (Tropic.X.D.donePos _ _ _ _ q40 (Tropic.X.NF.atom q6 q11) :); have q42 := (@Iff.mpr _ (Tropic.Good q6 true false q11) (@RTrop.le z.G 0 q3) q41 :); (q1 q42 :) :);
                                             have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :); have q47 := (fun (q45 : Tropic.Good q6 false false q11) => have q46 := (@Iff.mpr _ (Tropic.Good q6 true false q11)
                                             (@RTrop.le z.G 0 q3) (Tropic.Step.of_zero q6 q11 false q45) :); (q1 q46 :) :); have q48 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ q44 q47 :); have q49 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.weak q6 q13 _ _ q8 _ (Tropic.spot_intro q6 q13 0 q8 7 rfl rfl) q11 _ (@Tropic.spot_intro q6 q13 5 q11 7 rfl rfl) (@Tropic.X.G.lower q6 _ q11 (@XRTrop.val _ q3) rfl q47) q10
                                             (@Tropic.Mag.rightMark q6 _ _ _ q15)) _ (@Tropic.Mag.weak q6 q13 _ _ q11 _ (@Tropic.spot_intro q6 q13 5 q11 7 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 4 q12 7 rfl rfl) q44 q47
                                             (@Tropic.Mag.twoMark q6 _)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 4 q12 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q8 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                             (@Tropic.Op.impApp _ _ (@Scale.res_approx _ q2) (@Scale.small_mod _ I qi2))) q48 _ q49 (@Tropic.checked q6 q13 _ 7 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q20 q25) q50 :); (Tropic.Mag.finish _ _ q51 :)
                                           exact Classical.byContradiction q52))
  exact (div_le_iff₀ b.unit_pos).mpr (m.trans c)

/-- Test-score gain minus twice width. -/
def excess (_b : d.Band) (x y : (p.V.pow I).Sector) :=
  d.D (p.deck I) (y.lo ⊔ x.hi) - d.D (p.deck I) x.hi - 2*y.lo.leak x.hi

private theorem compete_left (x y : (p.V.pow I).Sector) :
    ∃ w : (p.V.pow I).Sector,
      b.level y - b.level x + b.excess x y/b.step ≤ b.slack x - b.slack w := by
  refine ⟨⟨y.lo ⊓ x.hi, y.lo ⊔ x.hi, inf_le_right.trans le_sup_right⟩,?_⟩
  unfold level slack excess
  rw [← sub_div,← add_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ b.step_pos.le
  simp only [pot,d.right_eq,Sub.leak_eq]
  linarith only [(d.score_left b.tilt).supermod (a := p.deck I) y.lo x.hi]

variable [compileScale.Small I] {b} {x y : (p.V.pow I).Sector}

theorem rated : (p.deck I).Rated := by
  apply p.deck_rated
  rw [Big,hcard_hFin]
  exact_mod_cast (show (hcard I : ℝˢ) ≤ EjN 12 by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 : (Hy ℝ) := hnatCast (hcard I)
                                                   let q3 : (Hy ℝ) := hnatCast (EjN 12)
                                                   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Ej 0
                                                   let q8 := Ej 5
                                                   let q9 := Tropic.Step.one q6
                                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) q4
                                                   have q11 := Tropic.Step.cmp_link q6 (Scale.v compileScale) q8 q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                   let q12 := Ej 12
                                                   let q13 := Q 510000000
                                                   let q14 := Tropic.Step.cost q6 (Scale.v compileScale)
                                                   let q15 := Tropic.Op.sub q6 q7 q12
                                                   let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8)
                                                                                      (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q7))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q7) (Tropic.fork q6 6 (fun h => q13)
                                                     fun h => q14)) (Tropic.fork q6 8 (fun h => Scale.v compileScale) (Tropic.fork q6 9 (fun h => q2) fun h => q15))) }
                                                   have q17 := Tropic.spot_intro q6 q16 2 (Tropic.Step.cost q6 q8) 11 rfl rfl
                                                   let q18 := Tropic.Mag.join q6 q7 q8
                                                   have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                   let q20 := Tropic.Step.two q6
                                                   have q21 := Tropic.Mag.weak q6 q16 q18 q20 q8 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q16 1 q8 11 rfl rfl) (Tropic.Step.cost q6 q8) (Tropic.Pack.spot (Nat.pow 11 2)) q17
                                                     (Tropic.Step.cost_lb q6 q8) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 q18)
                                                   have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q19) _ q21
                                                   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 11 rfl rfl))) _ q22
                                                   have q24 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                   have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q8 11 rfl rfl) q10 q11 _ q23 q24
                                                   have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl)
                                                   have q27 := Tropic.spot_intro q6 q16 4 (Tropic.Step.cost q6 q7) 11 rfl rfl
                                                   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                   have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) _ (Tropic.Mag.marked _ _ _ _ _ q27 q28)
                                                   have q31 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q7 q13)) (Tropic.Op.eqSub q6 q7 q13) (And.left (And.right (Ej_trigger 0)))
                                                   let q32 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q34
                                                   have q36 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q35
                                                   have q37 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q33 q36
                                                   have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q13) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q13) q37
                                                   have q39 := Tropic.X.D.good _ _ q13 _ _ _ q38 (Tropic.Step.of_zero _ _ false q31)
                                                   have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q32
                                                   have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q43
                                                   have q45 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q42 q44
                                                   have q49 := fun (q30 : ¬Tropic.Promo q6 true q13 q7) => have q40 := (Tropic.X.D.lack q6 q13 true q7 q35 (Tropic.X.NF.atom q6 q7) q30 :); have q46 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (Tropic.X.D.negate _ _ _ _ _ q40 q41) q39 q45 :); have q47 := (Tropic.X.D.doneNeg _ _ _ _ _ q46 (Tropic.X.NF.atom q6 q13) q33 :);
                                                     (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (@And.left _ _ (@Q_large _)) q47 :)
                                                   have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                                   have q53 := fun (q51 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q6 q13 true q51)
                                                   have q54 := Tropic.Mag.weak q6 q16 q18 q20 q7 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q6 q16 5 q7 11 rfl rfl) (Tropic.Step.cost q6 q7) (Tropic.Pack.spot (Nat.pow 11 4)) q27
                                                     (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_link _ q20 _ _ q50 q53) (Tropic.Mag.twoMark q6 q18)
                                                   have q55 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q6 q16 6 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q7 11 rfl rfl) q50 q53 (Tropic.Mag.twoMark q6 q18)
                                                   let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q64
                                                   have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q65
                                                   have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q63 q66
                                                   have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q67
                                                   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q74 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q62)
                                                   have q75 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q73 q74
                                                   let q76 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q62
                                                   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q78
                                                   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q79
                                                   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q12) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q12) q80
                                                   have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q12) (@EjN_cast _))
                                                   have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q36
                                                   have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q12) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q12) q83
                                                   have q85 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q7 q12) (@And.left _ _ (@Ej_trigger _))
                                                   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                   have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q41 q77 q86
                                                   have q88 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q84 q85) q87
                                                   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q76
                                                   have q90 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q43 q89
                                                   have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q45 q90
                                                   have q92 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q78 q43
                                                   have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q43
                                                   let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q76
                                                   have q95 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q43 q89 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q43 q77 q93
                                                   have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q95 q92
                                                   have q97 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q81 q82) (Tropic.X.D.plus _ _ _ _ _ _ q88 q39 q91) q96
                                                   have q98 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q63 q44
                                                   have q104 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                   have q105 := Tropic.spot_intro q6 q16 8 (Scale.v compileScale) 11 rfl rfl
                                                   have q107 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                   have q110 := fun (q108 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q108)
                                                   have q115 := fun (q106 : Tropic.Cmp q6 q20 q14 q9) => have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) q106 q110 (Tropic.Mag.twoMark q6 q7) :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 11 rfl rfl) _
                                                     (Tropic.Mag.plus _ _ _ _ q107 _ q111) (@Tropic.checked q6 q16 _ 11 rfl rfl) :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q8 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q8 11 rfl rfl) q10 q11 _ q113 (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                                                   have q116 := Tropic.Mag.weak q6 q16 q18 q20 q14 (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q6 q16 7 q14 11 rfl rfl) (Scale.v compileScale) (Tropic.Pack.spot (Nat.pow 11 8)) q105
                                                     (Tropic.Step.cost_ub _ _ q115) q110 (Tropic.Mag.twoMark q6 q18)
                                                   have q117 := Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_ub _ _ q115) q110
                                                   have q118 := Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q117 q19
                                                   have q119 := Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
                                                   have q120 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q14 11 rfl rfl) _ q119 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                                   have q122 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 12 rfl)
                                                   have q123 := @Iff.mp _ (¬Tropic.Cmp q6 q8 q12 q9) (@Iff.refl _) q122
                                                   have q128 := fun (q126 : ¬Tropic.Good q6 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.sign_cover _ _ q126)
                                                   have q129 := Tropic.X.D.good _ _ q15 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q32) (Tropic.X.NF.atom q6 q13) (Classical.byContradiction q128)
                                                   have q130 := Tropic.X.D.good _ _ q15 _ _ _ q38 (Tropic.Step.of_zero _ _ false q31)
                                                   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q132 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q131 q36
                                                   have q133 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q94 q35
                                                   let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q35 q94
                                                   have q135 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q78 q134
                                                   have q136 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q133 q135
                                                   have q137 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q81 q82) (Tropic.X.D.plus _ _ _ _ _ _ q129 q130 q132) q136
                                                   have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q134
                                                   have q140 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q78 q134 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q62) (@Cash.Proof.z (Hy ℝ)
                                                     (Tropic.X.NF.setup q6)) q134 q63 q139
                                                   have q147 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))))) 11 rfl rfl
                                                   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q89
                                                   have q154 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q34) q89 q35 (@Cash.Proof.z (Hy ℝ)
                                                     (Tropic.X.NF.setup q6)) q89 q42 q153
                                                   have q159 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))))) 11 rfl rfl
                                                   have q162 := fun (q1 : ¬q2 ≤ q3) => have q61 := (fun (q59 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3)
                                                     (@Tropic.Step.sign_cover q6 _ q59)) :); have q69 := (Tropic.X.D.good _ _ q13 _ _ _ q68 (Classical.byContradiction q61) :); have q102 := (fun (q58 : ¬Tropic.Cmp q6 q20 q13 q2) =>
                                                     have q70 := (Tropic.X.D.small q6 true q13 true q2 q65 (Tropic.X.NF.atom q6 q2) q58 :); have q72 := (Tropic.X.D.negate q6 true q13 q65 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                                     (⟨0, 1, 0⟩) q64) q70 q71 :); have q99 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q72 q69 q75) q97 q98 :); have q100 := (Tropic.X.D.doneNeg _ _ _ _ _ q99
                                                     (Tropic.X.NF.atom q6 q13) q33 :); (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (@And.left _ _ (@Q_large _)) q100 :) :);
                                                     have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) q53 :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 9 q2 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) (@Scale.small_mod _ _ qi1) q103 q120 :); have q150 := (fun (q57 : Tropic.Cmp q6 q20 q12 q15) => have q124 := (Tropic.Mag.weak q6 q16 q18 q20 q12
                                                     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q16 3 q12 11 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) q57
                                                     (Tropic.Step.cmp_z _ _ _ _ q123) (Tropic.Mag.twoMark q6 q18) :); have q143 := (fun (q125 : ¬Tropic.Cmp q6 q20 q15 q2) => have q138 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (@Tropic.X.D.negate q6 _ q15 q65 _ (@Tropic.X.D.small q6 _ q15 _ q2 q65 (Tropic.X.NF.atom q6 q2) q125) q71) (@Tropic.X.D.good q6 _ q15 _ _ _ q68 (Classical.byContradiction q61)) q75 :);
                                                     have q141 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q138 q137 q140) q84 :); (Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q123)
                                                     (Tropic.Step.sign_zero _ _ q141 q85) :) :); have q144 := (Tropic.Step.cmp_link _ _ _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q123) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9 q2 11 rfl rfl) (Classical.byContradiction q143) q144 (Tropic.Mag.twoMark q6 q18) :);
                                                     have q146 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q124 _ q145) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q6 q16 3 q12 11 rfl rfl) q123 q11 _ q146 q147 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q148) :) :); have q151 := (Tropic.X.D.negate _ _ _ _ _
                                                     (Tropic.X.D.small _ false _ true _ _ q84 q150) q87 :); have q156 := (fun (q56 : ¬Tropic.Cmp q6 q20 q12 q13) => have q152 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (@Tropic.X.D.small q6 _ q12 _ q13 _ (Tropic.X.NF.atom q6 q13) q56) (@Tropic.X.D.good q6 _ q12 _ _ _ q38 q31) q132 :); have q155 := (Tropic.X.D.donePos _ _ _ _
                                                     (Tropic.X.D.plus _ _ _ _ _ _ q151 q152 q154) (Tropic.X.NF.atom q6 q12) :); (Tropic.Step.cmp_z _ _ _ _ q123 q155 :) :); have q157 := (Tropic.Mag.weak q6 q16 q18 q20 q12 (Tropic.Pack.spot
                                                     (Nat.pow 11 3)) (Tropic.spot_intro q6 q16 3 q12 11 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q6 q16 6 q13 11 rfl rfl) (Classical.byContradiction q156)
                                                     (Tropic.Step.cmp_z _ _ _ _ q123) (Tropic.Mag.twoMark q6 q18) :); have q158 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q157) :);
                                                     have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q12 11 rfl rfl) q123 q11 _
                                                     (Tropic.Mag.plus _ _ _ _ q29 _ q158) q159 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q160) :)
                                                   exact Classical.byContradiction q162))

theorem Crisp.safe (hx : b.Crisp x) : (p.deck I).Safe x.lo ∧ (p.deck I).Safe x.hi := by
  apply d.safe_of_pot rated b.tint.1
  have h := b.peak_n (I := I)
  unfold Crisp slack at hx
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := pot d b.tilt (deck p I) x
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Ej 5
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 6) q7) (@Iff.refl _) q3
   have q9 := Tropic.Step.cmp_link q5 (Scale.v (EjS 6)) (Ej 6) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Ej 10
   let q11 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) (Ej 6)) q10) (Scale.v payScale)
   have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q11)
   have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
   let q14 := Scale.R.val q2
   let q15 := @min (NSA.Obj.El (fixed ℝ)) _ q14 (@Scale.R.val z.G 0)
   have q16 := Input.instLightGMarks z
   let q17 := pot d b.tilt (deck p I) (Sector.pow b.n I)
   let q18 := Scale.R.val (step b)
   let q19 := Scale.R.val (q17 - q2) / q18
   let q20 := Tropic.Op.mul q5 q18 q19
   let q21 := Scale.R.val q17
   let q22 := 0 - q21
   let q23 := max q22 0
   let q24 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => Ej 6) (Tropic.fork q5 4
                                      (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => q10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 7 (fun h => Ej 14) fun h => q15)) (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q19) fun h => q18) (Tropic.fork q5 11 (fun h => q20) fun h => q23))) }
   have q25 := Tropic.spot_intro q5 q24 2 (Tropic.Step.cost q5 q6) 13 rfl rfl
   have q26 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q13)
   have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q27
   let q29 := Tropic.Step.two q5
   have q30 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q24 1 q6 13 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q11)
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30)
   have q32 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
   have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q6 13 rfl rfl) q28 q9 _ q31 q32
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl)
   have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q34) _ (@Tropic.Mag.plus q5 q24 q11 _ (@Tropic.Mag.marked q5 q24 q11 _ _ (@Tropic.spot_intro q5 q24 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q5 q11 _ _
     (Tropic.Mag.leftMark _ _ _ _ q12))) _ (@Tropic.Mag.weak q5 q24 q11 q29 _ _ (Tropic.spot_intro q5 q24 3 (Ej 6) 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 4 _ 13 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.twoMark q5 q11)))
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3 (Ej 6) 13 rfl rfl) q8 q9 _ q35 (@Tropic.checked q5 q24 _ 13 rfl rfl)
   have q37 := Tropic.spot_intro q5 q24 6 (Tropic.Step.cost q5 q10) 13 rfl rfl
   have q38 := Tropic.Mag.marked _ _ _ _ _ q37 (@Tropic.Mag.rightMark q5 q11 _ q10 q12)
   have q39 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 6) q10 q7) (@Iff.refl _) q39
   have q41 := Tropic.Mag.weak q5 q24 q11 q29 q10 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q24 5 q10 13 rfl rfl) (Tropic.Step.cost q5 q10) (Tropic.Pack.spot (Nat.pow 13 6)) q37 (Tropic.Step.cost_lb q5 q10)
     (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5 q11)
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q34) _ (Tropic.Mag.plus _ _ _ _ q38 _ q41)
   have q43 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 5 q10 13 rfl rfl) q40 q9 _ q42 q43
   have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q36) q44
   have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Ej 14) q7) (@Iff.refl _) q46
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 7 (Ej 14) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q47) (@Tropic.Mag.rightMark q5 q11 _ _
     (Tropic.Mag.rootMark q5 q11))
   have q49 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 7))))) 13 rfl rfl
   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7 (Ej 14) 13 rfl rfl) q47 q9 _ q48 q49
   have q51 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q34)
   let q55 := Tropic.Step.zero q5
   let q56 := Tropic.Op.sub q5 q55 q15
   let q57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q59 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.subRow q5 q55 q15) (@Eq.refl (Hy ℝ) q55) (Tropic.X.NF.atom q5 q15) q58
   let q69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q69
   have q71 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q70
   have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q58 q71
   have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q15) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q15) q72
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q69
   let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q57
   have q78 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q70 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q57) q76 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q74 q58 q75
   let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q86
   have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q91 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q91
   let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q91
   have q95 := Tropic.X.NF.sub q5 q55 q21 q22 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q93 q94 (Tropic.Op.subRow q5 q55 q21) (@Eq.refl (Hy ℝ) q55) (Tropic.X.NF.atom q5 q21) q92
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q87
   have q98 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q93 q87 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q87 q96 q97
   have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q23 q22) (Tropic.X.NF.atom q5 q23) q95 q98
   have q100 := Tropic.X.D.good _ true q15 false _ _ q99 (Tropic.Op.maxX q5 q22 q55)
   have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q93
   have q103 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q93 q87 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q86) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q93 q101 q102
   have q104 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q77 q93
   have q105 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q76 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q93 q77)
   have q106 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q104 q105
   let q108 := Tropic.Op.inv q5 q18
   let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q108 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q110 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q109
   have q111 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q110
   have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 (@Eq.refl Bool true)
   have q113 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q110
   have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q109)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) q109))
   have q116 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q112 q114 q115
   let q117 := q21 - q14
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q93
   have q120 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q76 q93 q70 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q93 q118 q119
   have q121 := Tropic.X.NF.sub q5 q21 q14 q117 q93 q70 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q76 q93) (Tropic.Op.subRow q5 q21 q14) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q14) q120
   have q122 := Tropic.X.NF.mul _ q117 _ q19 _ _ _ (Tropic.Op.divRow q5 q117 q18) q121 (Tropic.X.NF.atom q5 q108) q116
   have q123 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q18 _ _ _ 1 q110
   have q124 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q123
   have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
   have q126 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q123
   have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
   let q128 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) q109
   let q129 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) q128
   let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q129
   let q131 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q128
   let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q131
   have q133 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q130 q132
   have q134 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q125 q127 q133
   have q135 := Tropic.X.NF.mul _ q18 q19 q20 _ _ _ rfl (Tropic.X.NF.atom q5 q18) q122 q134
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q138 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q130 q132 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q129) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q136 q137 q75
   have q140 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q91
   have q141 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q140 (@Eq.refl Bool true)
   have q142 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q128
   have q143 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q142
   have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   have q145 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q94 q130
   have q146 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨1, 0, 0⟩) q128) q93 q94 q130 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q130 q94) q141 q144 q145
   let q147 := Tropic.Op.mul q5 q18 q108
   let q148 := Tropic.Op.sub q5 q147 q7
   let q149 := Tropic.Op.mul q5 q148 q93
   have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   have q151 := Tropic.X.NF.mul _ q18 _ q147 _ _ _ rfl (Tropic.X.NF.atom q5 q18) (Tropic.X.NF.atom q5 q108) q150
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q128)
   have q154 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q153
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q147 q7) q151 (Tropic.X.NF.one q5) q154
   have q156 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q149) q155 (@Eq.refl (Hy ℝ) q93) q146
   have q158 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   have q162 := fun (q157 : Tropic.Good q5 false false q18) => have q159 := (Iff.mpr (Tropic.Step.inv_good q5 q18 q108 rfl false false) q157 :); have q160 := (Iff.mp (Tropic.Step.inv_good q5 q18 q108 rfl true true)
     (Tropic.Step.of_zero _ _ true q159) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q55 q18) q158 q160 :)
   have q163 := Tropic.Step.of_zero _ q149 false (Tropic.X.clearEq _ _ q108 q93 rfl q162)
   let q164 := Tropic.Op.mul q5 q148 q70
   have q165 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q69
   have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 (@Eq.refl Bool true)
   have q167 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q142
   have q168 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
   have q169 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131)
   have q170 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q166 q168 q169
   have q171 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q164) q155 (@Eq.refl (Hy ℝ) q70) q170
   have q172 := Tropic.Step.of_zero _ q164 true (Tropic.X.clearEq _ _ q108 q70 rfl q162)
   have q173 := Tropic.X.D.good q5 true q15 true q164 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131)) q171 q172
   have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131) q70 q132 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q118 q174 q75
   have q176 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q130 q70
   have q177 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q94 q132
   have q178 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q70 q130) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q132 q94)
   have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q176 q177 q178
   have q180 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q156 q163) (Tropic.X.D.negate _ _ _ _ _ q173 q175) q179
   have q181 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q70 q94
   have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q183 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q70 q130 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q129) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q70 q182 q71
   have q184 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q94
   have q185 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q132 q94 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q94 q174 q184
   have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q183 q185 q181
   have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q77
   have q188 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q93 q77 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q77 q96 q187
   have q189 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q76 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q93 q77) q70 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q77 q77 q118 q188 q187
   have q193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q202 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 10 q18 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) (@And.left _ _ (@And.right _ _ (@step_size z qi1 m p d b))) q162 (@Tropic.Mag.rightMark q5 q11 _ _
     (Tropic.Mag.rootMark q5 q11))
   have q210 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (min q2 0))) => have q63 := (fun (q54 : ¬Tropic.Cmp q5 q29 q15 q56) => have q60 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q59 q54) q58 :);
     have q61 := (Tropic.X.D.donePos _ _ _ _ q60 (Tropic.X.NF.atom q5 q15) :); (Tropic.Step.cmp_z q5 (Scale.v payScale) q15 q7 q1 q61 :) :); have q64 := (Tropic.Step.cmp_z q5 (Scale.v payScale) q15 q7 q1 :); have q67 := (fun
     (q65 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q14 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q64 (Tropic.Op.minComp q5 q14 q55 q65) :); have q68 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q67) :); have q79 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q73 q68) q78 :); have q85 := (fun (q80 : Tropic.Cmp q5 q29 q15 q23) => have q81 := (Tropic.Mag.strong _ _ q11 _ _ _
     (Tropic.spot_intro q5 q24 12 q23 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Peak.nonneg z qi1 m p d _ _ _ h)) (Tropic.Step.cmp_link _ _ _ _ q80 q64) :);
     have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 8 q15 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 12 q23 13 rfl rfl) q80 q64 (Tropic.Mag.twoMark q5 q11) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q15 13 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) (@Tropic.checked q5 q24 _ 13 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q45 q50) q83 :); (Tropic.Mag.finish _ _ q84 :) :); have q88 := (Tropic.X.D.small q5 true q15 true q23 q87 (Tropic.X.NF.atom q5 q23) q85 :); have q90 := (Tropic.X.D.negate q5 true q15 q87 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q86) q88 q89 :); have q107 := (Tropic.X.D.plus _ _ _ _ _ _ q79 (Tropic.X.D.plus _ _ _ _ _ _ q90 q100 q103) q106 :); have q197 := (fun (q53 : ¬Tropic.Promo q5 true q15 q20) =>
     have q139 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q135 q53) q138 :); have q190 := (Tropic.X.D.plus _ _ _ _ _ _ q107 (Tropic.X.D.plus _ _ _ _ _ _ q139 q180 q186) q189 :); have q191 := (Tropic.X.D.donePos _ _ _ _ q190
     (Tropic.X.NF.atom q5 q15) :); have q192 := (Tropic.X.D.good _ _ q56 _ _ q77 (Tropic.X.NF.atom q5 q15) q191 :); have q194 := (Tropic.X.D.doneNeg q5 true q56 q77 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨0, 1, 0⟩) q57) q192 q59 q193 :); have q195 := (Tropic.Step.sign_zero _ q56 (Tropic.Op.minY q5 q14 q55) q194 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q64 q195 :) :); have q198 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q197) :); have q200 := (fun (q52 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_link _ q29 _ _ q198 q64 (Tropic.Step.prod_right q5 q18 q19 q20 rfl q52) :); have q201 := (Tropic.Mag.strong _ _ q11 _ _ _
     (Tropic.spot_intro q5 q24 9 q19 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hx) q200 :); have q203 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q24 8 q15 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 11 q20 13 rfl rfl) q198 q64 (Tropic.Mag.twoMark q5 q11) :); have q204 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q24 10 q18 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q19 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 11 q20 13 rfl rfl) (@Eq.refl (Hy ℝ) q20) (Tropic.Step.cmp_link _ q29 _ _ q198 q64) :); have q205 := (Tropic.Mag.ofUnit q5 q24 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10))
     (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ q202 _ (Tropic.Mag.plus _ _ _ _ q205 _ q203) :); have q207 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q51 _ q201) _ q206 :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q15 13 rfl rfl) q1 q9 _ q207 (@Tropic.checked q5 q24 _ 13 rfl
     (@Eq.refl Bool true)) :); have q209 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q50) q208 :); (Tropic.Mag.finish _ _ q209 :)
   exact Classical.byContradiction q210)

/-- Central accounting: level gain plus normalized excess is at most
  possible normalized potential gain (`compete_left`), so length increase plus
  normalized excess nonpositive through compilation scale. -/
theorem Tight.bank (hx : b.Tight x) (hy : b.Tight y) :
    ((b.length y).val - (b.length x).val) + (b.excess x y/b.step).val
      ≤ₐ[compileScale.v] 0 := by
  obtain ⟨w,h⟩ := b.compete_left x y
  have c := hx.2.2
  unfold Crisp at c
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.v compileScale
   let q3 := Scale.R.val (length b y)
   let q4 := Scale.R.val (length b x)
   let q5 := excess b x y / step b
   let q6 := q3 - q4 + Scale.R.val q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q6 - 0
   let q12 := max q11 0
   let q13 := Scale.R.val (slack b w)
   let q14 := 0 - q13
   let q15 := max q14 0
   let q17 := Tropic.Step.zero q9
   let q18 := Tropic.Op.sub q9 q12 q17
   let q20 := Tropic.Step.one q9
   have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 14 rfl)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 6) (Ej 14) q20) (@Iff.refl _) q22
   have q24 := Tropic.Step.cmp_link q9 (Scale.v payScale) (Ej 14) q20 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
   let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q25
   have q27 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q26
   have q28 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ (Tropic.Op.subRow q9 q12 q17) (Tropic.X.NF.atom q9 q12) (@Eq.refl (Hy ℝ) q17) q27
   let q33 := Scale.R.val (excess b x y)
   let q34 := Tropic.Op.inv q9 (Scale.R.val (step b))
   let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q36 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q35
   have q37 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q33 _ _ _ 1 q36
   have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
   let q39 := q33 / Scale.R.val (step b)
   have q40 := Tropic.X.NF.mul _ q33 _ q39 _ _ _ (Tropic.Op.divRow q9 q33 (Scale.R.val (step b))) (Tropic.X.NF.atom q9 q33) (Tropic.X.NF.atom q9 q34) q38
   let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q43
   have q45 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q44
   have q46 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q42 q45
   have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q3 q4) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q4) q46
   let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q33 (nat_lit 1) q35
   let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q48
   have q50 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q44 q49
   let q51 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q49 q44
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q41
   have q53 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q51 q52
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q50 q53
   let q55 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q51 q52
   have q56 := Tropic.X.NF.add q9 (q3 - q4) q39 q6 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q44 q52) q49 q55 (@Eq.refl (Hy ℝ) q6) q47 q40 q54
   have q57 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q55
   have q58 := Tropic.X.NF.sub q9 q6 q17 q11 q55 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q55 (Tropic.Op.subRow q9 q6 q17) q56 (@Eq.refl (Hy ℝ) q17) q57
   have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q26
   have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q48
   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q43
   have q65 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q63 q64 q49 q44 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q60 q61 q62
   have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q66 q27
   have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q65 q67 q59
   have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q12 q11) (Tropic.X.NF.atom q9 q12) q58 q68
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q41
   let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q25
   have q77 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q26 q75 q76 q52 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q74 q66 q62
   have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q65 q77 q62
   let q81 := Scale.R.val (level b x)
   let q82 := q4 - q81
   let q84 := Scale.R.val (level b y)
   let q85 := q3 - q84
   let q86 := Scale.R.val (slack b x)
   let q87 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q15) (Tropic.fork q9 1 (fun h => q20) fun h => q12)) (Tropic.fork q9 3 (fun h => q82) (Tropic.fork q9 4 (fun h => q85) fun h => q86)) }
   have q88 := @Iff.mp _ (¬Tropic.Cmp q9 q2 q20 q82) (@Iff.refl _) (@same _ qi1 _ _ _ qi2 _ _ _ qi3 hx)
   have q91 := Tropic.checked q9 q87 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q81 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q75
   let q97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q94
   let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q94
   have q99 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q97 q75 q98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q75 q95 q96
   have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q4 q81) (Tropic.X.NF.atom q9 q4) (Tropic.X.NF.atom q9 q81) q99
   let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q84 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q107 q45
   have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q3 q84) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q84) q108
   let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q106
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q112 q107 q62
   have q114 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q97 q64
   let q115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q106
   have q116 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q75 q115
   have q117 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q64 q97) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q115 q75)
   have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q114 q116 q117
   have q120 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q49
   have q121 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q112 q120
   have q122 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q49 q97
   let q123 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q49 q97
   have q124 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) q64 q97 q51 q49 q123 q121 q122
   have q125 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q76 q115
   let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q115 q76
   have q127 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q126
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q125 q42 q127
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q123 q126
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q124 q128 q129
   let q135 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q86 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q136 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q135
   have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q139 := Scale.R.val (level b y - level b x) + Scale.R.val q5
   have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q115
   have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q95 q140
   let q142 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q97 q115
   have q143 := Tropic.X.NF.sub q9 q84 q81 (q84 - q81) q115 q98 q142 (Tropic.Op.subRow q9 q84 q81) (Tropic.X.NF.atom q9 q84) (Tropic.X.NF.atom q9 q81) q141
   have q144 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q97 q49
   have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q123 q115
   let q146 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q123 q115
   have q147 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q97 q115 q49 q123 q146 q144 q145
   have q148 := Tropic.X.NF.add q9 (q84 - q81) q39 q139 q142 q49 q146 (@Eq.refl (Hy ℝ) q139) q143 q40 q147
   have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q97
   have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q149 q150
   have q152 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q151 q122
   let q153 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q115
   have q156 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q154 q155
   have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q152 q156 q145
   let q158 := q86 - q13
   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q136
   let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q153
   let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q153
   have q163 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q136 q161 q162 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q136 q159 q160
   have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q86 q13) (Tropic.X.NF.atom q9 q86) (Tropic.X.NF.atom q9 q13) q163
   have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q139 q158) q148 q164 q157
   have q166 := @Iff.mp (Scale.R.val (level b y - level b x + q5) ≤ Scale.R.val (slack b x - slack b w)) (Tropic.Good q9 true true (Tropic.Op.sub q9 q139 q158)) (Tropic.Op.leSub q9 q139 q158) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
   have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q167 q154 q62
   have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q95 q149 q62
   have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q169 q170 q62
   have q172 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q171 q168 q62
   have q173 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q165 q166) q172
   have q174 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q63 q98
   have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q98
   have q176 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q9) q98 q136 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q135) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q98 q149 q175
   have q177 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q176 q174
   let q178 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q63 q98
   let q179 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q110 q161
   have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q178 q179
   have q181 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q177 q180
   have q183 := Tropic.X.NF.sub q9 q17 q13 q14 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q162 q161 (Tropic.Op.subRow q9 q17 q13) rfl (Tropic.X.NF.atom q9 q13) q159
   let q184 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q185 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q184
   have q186 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q185
   have q187 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q154 q186
   have q188 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q15 q14) (Tropic.X.NF.atom q9 q15) q183 q187
   have q189 := Tropic.X.D.good _ true q12 false _ _ q188 (Tropic.Op.maxX q9 q14 q17)
   have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q162
   have q195 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) q185 q162 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q184) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q162 q193 q194
   have q196 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q110
   have q197 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q110 q161 q162 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q110 q159 q196
   have q198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q178 q110
   let q199 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q178 q110
   have q200 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q178 q179 q162 q110 q199 q197 q198
   have q202 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q169 q95 q62
   have q203 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q76
   have q204 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q115 q76 q110 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q76 q167 q203
   have q205 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q123 q126 q178 q110 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q76 q76 q202 q204 q203
   have q207 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q215 := @Iff.mp _ (¬Tropic.Cmp q9 q2 q20 q15) (@Iff.refl _) (@nn _ qi1 m p _ qi2 d b qi3 w)
   have q217 := Tropic.checked q9 q87 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q219 := fun (q1 : ¬AlmostLE q2 q6 0) => have q21 := (fun (q19 : ¬Tropic.Cmp q9 q2 q20 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q31 := (fun (q16 : ¬Tropic.Cmp q9 q10 q12 q18) => have q29 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q28 q16) (Tropic.X.NF.atom q9 q12) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 q29 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :);
     have q72 := (fun (q70 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q12 q11)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q32 (Tropic.Op.maxComp q9 q11 q17 q70) :); have q73 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q72) :); have q79 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q69 q73) q78 :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q87 1 q20 7 rfl rfl) _ _
     (Tropic.spot_intro q9 q87 2 q12 7 rfl rfl) (Classical.byContradiction q21) q24 (Tropic.Mag.rootMark q9 q2) :); have q93 := (fun (q80 : Tropic.Promo q9 false q12 q82) => have q83 := (Tropic.Step.cmp_link _ q10 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q80) q32 :); have q90 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q87 2 q12 7 rfl rfl) _ _ (Tropic.spot_intro q9 q87 3 q82 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q32
     (Tropic.Mag.twoMark q9 q2) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q87 3 q82 7 rfl rfl) _ _ (Tropic.spot_intro q9 q87 1 q20 7 rfl rfl) q88 q83 _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) q91 :);
     (Tropic.Mag.finish _ _ q92 :) :); have q101 := (Tropic.X.D.lack q9 q12 false q82 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q97 q75) q100 q93 :); have q105 := (fun (q102 : Tropic.Promo q9 true q12 q85) =>
     have q103 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q102) q32 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q87 4 q85 7 rfl rfl) _ _ (Tropic.spot_intro q9 q87 1 q20 7 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@same z qi1 m p I qi2 d b y qi3 hy)) q103 _ (@Tropic.Mag.plus q9 q87 q2 _ q89 _ (@Tropic.Mag.weak q9 q87 q2 q10 q12 _ (Tropic.spot_intro q9 q87 2 q12 7 rfl rfl) q85 _
     (Tropic.spot_intro q9 q87 4 q85 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q102) q32 (Tropic.Mag.twoMark q9 q2))) (@Tropic.checked q9 q87 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q104 :) :);
     have q111 := (Tropic.X.D.lack q9 q12 true q85 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q44 q110) q109 q105 :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ q101 (Tropic.X.D.negate _ _ _ _ _ q111 q113) q118 :); have q134 := (fun
     (q131 : Tropic.Promo q9 true q12 q86) => have q132 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) q32 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q87 5 q86 7 rfl rfl) _ _
     (Tropic.spot_intro q9 q87 1 q20 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) c) q132 _ (@Tropic.Mag.plus q9 q87 q2 _ q89 _ (@Tropic.Mag.weak q9 q87 q2 q10 q12 _ (Tropic.spot_intro q9 q87 2 q12 7 rfl rfl) q86 _
     (Tropic.spot_intro q9 q87 5 q86 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q131) q32 (Tropic.Mag.twoMark q9 q2))) (@Tropic.checked q9 q87 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q133 :) :);
     have q137 := (Tropic.X.D.lack q9 q12 true q86 q136 (Tropic.X.NF.atom q9 q86) q134 :); have q182 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q137 q138) q173 q181 :); have q213 := (fun
     (q7 : ¬Tropic.Cmp q9 q10 q12 q15) => have q190 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q9 q15) q7 :); have q192 := (Tropic.X.D.negate q9 true q12 q185 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
     (⟨0, 1, 0⟩) q184) q190 q191 :); have q201 := (Tropic.X.D.plus _ _ _ _ _ _ q182 (Tropic.X.D.plus _ _ _ _ _ _ q192 q189 q195) q200 :); have q206 := (Tropic.X.D.plus q9 true q12 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q9) q123 q126) q199 q76 (Tropic.X.D.plus _ _ _ _ _ _ q79 q119 q130) q201 q205 :); have q208 := (Tropic.X.D.doneNeg q9 true q12 q76 q26 q206 (Tropic.X.NF.atom q9 q12) q207 :);
     have q209 := (Tropic.X.D.good _ _ q18 _ _ q26 (Tropic.X.NF.atom q9 q12) q208 :); have q210 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q209 q74) q28 q207 :); have q211 := (Tropic.Step.sign_zero _ q18
     (Tropic.Op.maxY q9 q11 q17) q210 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q32 q211 :) :); have q214 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q213) q32 :);
     have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q87 2 q12 7 rfl rfl) _ _ (Tropic.spot_intro q9 q87 0 q15 7 rfl rfl) (Classical.byContradiction q213) q32 (Tropic.Mag.twoMark q9 q2) :);
     have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q87 0 q15 7 rfl rfl) _ _ (Tropic.spot_intro q9 q87 1 q20 7 rfl rfl) q215 q214 _ (Tropic.Mag.plus _ _ _ _ q89 _ q216) q217 :); (Tropic.Mag.finish _ _ q218 :)
   exact Classical.byContradiction q219)

theorem Tight.safe_lo (hx : b.Tight x) : (p.deck I).Safe x.lo := hx.2.2.safe.1

theorem Tight.safe_hi (hx : b.Tight x) : (p.deck I).Safe x.hi := hx.2.2.safe.2

set_option maxHeartbeats 4000000 in
/-- Width pays for length gains (using near monotonicity of aggregate price). -/
theorem Tight.width (hx : b.Tight x) (hy : b.Tight y) :
    (b.length y - b.length x).val ≤ₐ[compileScale.v] (y.lo.leak x.hi/b.unit).val := by
  have m := rated.D_mono d hx.safe_hi (hy.safe_lo.sup hx.safe_hi) le_sup_right
  have bank := hx.bank hy
  rw [excess,sub_div (_ - _)] at bank
  rw [unit,div_div_eq_mul_div,mul_comm _ (2 : z.G.R)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _
   let q2 := Scale.v compileScale
   let q3 := length b y
   let q4 := length b x
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := Input.instLightGMarks z
   let q7 := Sub.leak y.lo x.hi
   let q8 := Scale.R.val (2 * q7 / step b)
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.one q11
   have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 10) (Ej 14) q12) (@Iff.refl _) q9
   have q14 := Tropic.Step.cmp_link q11 (Scale.v payScale) (Ej 14) q12 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q15 := Ej 5
   let q16 := Ej 6
   let q17 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Ej 0) q15) q16) (Scale.v feeScale)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q17)
   have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   let q20 := Tropic.Step.cost q11 q2
   let q21 := Scale.v (EjS 6)
   let q22 := Tropic.Step.cost q11 q21
   let q23 := Tropic.Step.cost q11 q16
   let q24 := Scale.R.val (D d (deck p I) x.hi)
   let q25 := Scale.R.val (D d (deck p I) (y.lo ⊔ x.hi))
   let q26 := q24 - q25
   let q27 := max q26 0
   let q28 := Scale.R.val (step b)
   let q29 := Tropic.Op.inv q11 q28
   let q30 := Scale.R.val (q3 - q4) - q8
   let q31 := max q30 0
   let q32 := Scale.R.val q3 - Scale.R.val q4
   let q33 := D d (deck p I) (y.lo ⊔ x.hi) - D d (deck p I) x.hi
   let q34 := q33 / step b
   let q35 := 2 * q7 / step b
   let q36 := q32 + Scale.R.val (q34 - q35)
   let q37 := q36 - 0
   let q38 := max q37 0
   let q39 : (Tropic.Basis q11) := { base := 15, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q20) fun h => q12) (Tropic.fork q11 2 (fun h => q2) fun h => q22)) (Tropic.fork q11 5
                                       (Tropic.fork q11 4 (fun h => q21) fun h => q15) (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q15) fun h => q16))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q23) fun h =>
     Ej 10) (Tropic.fork q11 10 (fun h => q27) fun h => q28)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => q29) fun h => q31) (Tropic.fork q11 14 (fun h => Tropic.Op.mul q11 q29 q27) fun h => q38))) }
   have q40 := Tropic.spot_intro q11 q39 6 (Tropic.Step.cost q11 q15) 15 rfl rfl
   have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) q15 q12) (@Iff.refl _) q41
   let q43 := Tropic.Step.two q11
   have q44 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q11 q39 5 q15 15 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q11 q15) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q11 q17)
   have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q40 q19) _ q44
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 1 q12 15 rfl rfl))) _ q45
   have q47 := Tropic.checked q11 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 5 q15 15 rfl rfl) q42 q14 _ q46 q47
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl)
   have q50 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q39 8 q23 15 rfl rfl) (@Tropic.Mag.rightMark q11 q17 _ q16 q18)
   have q51 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q16 q12) (@Iff.refl _) q51
   have q53 := Tropic.Mag.weak q11 q39 q17 q43 q16 (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q11 q39 7 q16 15 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q11 q39 8 q23 15 rfl rfl)
     (Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q11 q17)
   have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q49) _ (Tropic.Mag.plus _ _ _ _ q50 _ q53)
   have q55 := Tropic.checked q11 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 7 q16 15 rfl rfl) q52 q14 _ q54 q55
   have q57 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q58 := @Iff.mp _ (¬Tropic.Cmp q11 q16 (Ej 10) q12) (@Iff.refl _) q57
   have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 9 (Ej 10) 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.rightMark q11 q17 _ _
     (Tropic.Mag.rootMark q11 q17))
   have q60 := Tropic.checked q11 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 9))))) 15 rfl rfl
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 9 (Ej 10) 15 rfl rfl) q58 q14 _ q59 q60
   have q62 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q56) q61
   let q66 := Tropic.Step.zero q11
   let q67 := Tropic.Op.sub q11 q31 q66
   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q70
   have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q71
   have q73 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q31 q66) (Tropic.X.NF.atom q11 q31) (@Eq.refl (Hy ℝ) q66) q72
   let q78 := Scale.R.val q7
   let q79 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q78
   have q80 := Tropic.Op.scaleMul q11 2 q78 q79 1 2 rfl (Tropic.Op.castRow q11 2)
   let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q78 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q82 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q81
   have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 (@Eq.refl Bool true)
   have q84 := Tropic.X.NF.scale q11 q78 q79 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q81) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q81) 0 2 1 0 (@Eq.refl Bool true) q80 (Tropic.X.NF.atom q11 q78) q83
   let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q86 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q85
   have q87 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) q78 _ _ _ 1 q86
   have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q87 (@Eq.refl Bool true)
   let q89 := Scale.R.val (2 * q7) / q28
   have q90 := Tropic.X.NF.mul _ q79 _ q89 _ _ _ (Tropic.Op.divRow q11 q79 q28) q84 (Tropic.X.NF.atom q11 q29) q88
   have q91 := Tropic.Op.subRow q11 (Scale.R.val q3) (Scale.R.val q4)
   let q92 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q94
   have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q95
   have q97 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q93 q96
   have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ q91 (Tropic.X.NF.atom q11 (Scale.R.val q3)) (Tropic.X.NF.atom q11 (Scale.R.val q4)) q97
   let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q78 (nat_lit 1) q85
   have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q99 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q101 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q92
   have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q101
   have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q100 q102
   have q104 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q95 q101
   have q105 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q103 q104
   let q106 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q95 q101
   let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q99
   let q108 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q99
   let q109 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q101 q108
   have q110 := Tropic.X.NF.sub q11 q32 q89 q30 q106 q107 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q95 q109) (Tropic.Op.subRow q11 q32 q89) q98 q90 q105
   have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q71
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q99 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q116 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q113 q114 q115
   have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q116 q72
   have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q111 q117 q112
   have q119 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q31 q30) (Tropic.X.NF.atom q11 q31) q110 q118
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q125 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q92) q107
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q70
   have q127 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q71 q125 q126 q109 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q124 q116 q115
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q111 q127 q115
   let q133 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q134 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q133
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q133
   have q139 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q95 q137
   let q140 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q137 q95
   let q141 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q126 q109
   have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q140 q141
   have q143 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q139 q142
   let q144 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q145 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q11) q144
   have q146 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q29 _ _ _ 1 q145
   have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q146 (@Eq.refl Bool true)
   let q148 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q149 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q11) q148
   have q150 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) q29 _ _ _ 1 q149
   have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 (@Eq.refl Bool true)
   let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q29 (nat_lit 1) q144
   let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q152
   let q154 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q29 (nat_lit 1) q148
   let q155 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q154
   have q156 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q153 q155
   have q157 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q147 q151 q156
   let q158 := q25 - q24
   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q148)
   have q161 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q159 q160
   have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q25 q24) (Tropic.X.NF.atom q11 q25) (Tropic.X.NF.atom q11 q24) q161
   let q163 := Scale.R.val q33 / q28
   have q164 := Tropic.X.NF.mul _ q158 _ q163 _ _ _ (Tropic.Op.divRow q11 q158 q28) q162 (Tropic.X.NF.atom q11 q29) q157
   have q165 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q153
   have q166 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q100 q165
   have q167 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q155 q153
   have q168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q166 q167
   let q169 := Scale.R.val q34 - Scale.R.val q35
   let q170 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q155 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q153 q108)
   have q171 := Tropic.X.NF.sub q11 q163 q89 q169 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q155 q153) q107 q170 (Tropic.Op.subRow q11 q163 q89) q164 q90 q168
   have q172 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q95 q155
   have q173 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q101 q108
   have q174 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q153 q109
   have q175 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q173 q174
   let q176 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q155 q95
   let q177 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q153 q109
   have q178 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q176 q177
   have q179 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q172 q175 q178
   let q180 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q176 q177
   have q181 := Tropic.X.NF.add q11 q32 q169 q36 q106 q170 q180 (@Eq.refl (Hy ℝ) q36) q98 q171 q179
   have q182 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q180
   have q183 := Tropic.X.NF.sub q11 q36 q66 q37 q180 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q180 (Tropic.Op.subRow q11 q36 q66) q181 (@Eq.refl (Hy ℝ) q66) q182
   have q184 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q134
   have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q186 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q154
   let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q94
   have q188 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q186 q187 q155 q95 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q185 q111 q115
   have q189 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q188 q184
   have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q152
   have q192 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q191 q125 q153 q109 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q190 q116 q115
   have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q189 q192 q184
   have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q38 q37) (Tropic.X.NF.atom q11 q38) q183 q193
   have q195 := Tropic.X.D.good _ true q31 false _ _ q194 (Tropic.Op.maxX q11 q37 q66)
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q148 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q144)
   have q198 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q196 q197
   have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q24 q25) (Tropic.X.NF.atom q11 q24) (Tropic.X.NF.atom q11 q25) q198
   have q200 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q202 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q201)
   have q203 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q159 q202
   have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q203 q200 q202
   have q205 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q27 q26) (Tropic.X.NF.atom q11 q27) q199 q204
   have q206 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q144
   have q207 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q11) q29 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) q144 q144 1 q206
   have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q207 (@Eq.refl Bool true)
   have q209 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q201
   have q210 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q11) q29 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) q201 q201 1 q209
   have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 (@Eq.refl Bool true)
   let q212 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q29 (nat_lit 1) q201
   let q213 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q212
   have q214 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q213 q153
   have q215 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q211 q208 q214
   have q216 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q148
   have q217 := @Cash.Proof.preL (Hy ℝ) (Tropic.X.NF.setup q11) q29 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)) q148 q148 1 q216
   have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q217 (@Eq.refl Bool true)
   have q219 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q213 q153) q155
   have q220 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q215 q218 q219
   have q221 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl (Tropic.X.NF.atom q11 q29) q205 q220
   have q223 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 qi2 p d b))
   have q225 := fun (q222 : ¬Tropic.Good q11 true false q29) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q66 q28) q223 (@Iff.mp _ _
     (@Tropic.Step.inv_good q11 q28 q29 rfl _ _) (@Tropic.Step.sign_cover q11 q29 q222))
   have q226 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q11 q29 (Tropic.Op.sub q11 q27 q26))
   have q227 := Tropic.Step.prod_sign _ _ _ _ q226 _ false (Classical.byContradiction q225) (Tropic.Op.maxX q11 q26 q66)
   have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q230 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q153
   have q231 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q228 q230
   have q232 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q231 q167
   have q234 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q125
   have q235 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) q191 q125 q153 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q125 q190 q234
   have q236 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q187
   have q237 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q11) q186 q187 q155 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q187 q185 q236
   have q238 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q134 q187
   let q239 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q134 q187
   have q240 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q134 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q186 q187) q155 q187 q239 q237 q238
   have q241 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q239 q125
   have q242 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q240 q235 q241
   have q243 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q245 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q137 q95 q134 q187 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q243 q244 q115
   have q246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q126
   have q247 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q93 q100 q115
   have q248 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q247 q246
   have q249 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q126
   have q250 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q140 q141 q239 q125 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q126 q126 q245 q248 q249
   have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q265 := fun (q261 : Tropic.Good q11 false false q28) => have q262 := (Iff.mpr (Tropic.Step.inv_good q11 q28 q29 rfl false false) q261 :); have q263 := (Iff.mp (Tropic.Step.inv_good q11 q28 q29 rfl true true)
     (Tropic.Step.of_zero _ _ true q262) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q66 q28) q223 q263 :)
   have q266 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q39 11 q28 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 12 q29 15 rfl rfl) (@Eq.refl (Hy ℝ) q29) q265
   have q267 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q266)
   have q268 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q270 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q49)
   have q273 := fun (q271 : Tropic.Good q11 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q271)
   have q278 := fun (q269 : Tropic.Cmp q11 q43 q20 q12) => have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 0 q20 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) q269 q273 (Tropic.Mag.twoMark q11 (Ej 0)) :);
     have q275 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q39 0 q20 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q270 _ q274) (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q39 5 q15 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q42) q275 :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 5 q15 15 rfl rfl) q42 q14 _ q276 (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q277 :)
   have q279 := Tropic.Mag.weak q11 q39 q17 q43 q20 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q11 q39 0 q20 15 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q11 q39 2 q2 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q278) q273 (Tropic.Mag.twoMark q11 q17)
   have q280 := Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.cost_ub _ _ q278) q273
   have q281 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q280 q19
   have q282 := Tropic.Mag.plus _ _ _ _ q268 _ (Tropic.Mag.plus _ _ _ _ q279 _ q281)
   have q283 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q39 0 q20 15 rfl rfl) _ q282 (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true))
   have q288 := fun (q286 : ¬Tropic.Cmp q11 q21 q12 q28) => @Iff.mp _ (¬¬Grow q21 1 q28) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size z qi1 qi2 p d b))) (@Iff.mpr _ _ (@Iff.refl _) q286)
   have q292 := fun (q290 : Tropic.Good q11 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q290)
   have q310 := fun (q1 : ¬AlmostLE q2 (Scale.R.val (q3 - q4)) q8) => have q69 := (fun (q68 : ¬Tropic.Cmp q11 q2 q12 q31) => q1 (@Iff.mpr _ _ (@Iff.refl _) q68) :); have q76 := (fun (q65 : ¬Tropic.Cmp q11 q43 q31 q67) =>
     have q74 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q73 q65) (Tropic.X.NF.atom q11 q31) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q14 q74 :) :);
     have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q14 :); have q122 := (fun (q120 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q31 q30)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q77
     (Tropic.Op.maxComp q11 q30 q66 q120) :); have q123 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q122) :); have q129 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q31 _ _ _ q119 q123) q128 :); have q132 := (fun
     (q130 : Tropic.Cmp q11 q43 q31 q38) => have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 15 q38 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) bank)
     (Tropic.Step.cmp_link _ _ _ _ q130 q77) _ (@Tropic.Mag.plus q11 q39 q2 _ (@Tropic.Mag.weak q11 q39 q2 q2 q12 _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) q31 _ (@Tropic.spot_intro q11 q39 13 q31 15 rfl rfl)
     (Classical.byContradiction q69) q14 (@Tropic.Mag.rootMark q11 q2)) _ (@Tropic.Mag.weak q11 q39 q2 q43 q31 _ (@Tropic.spot_intro q11 q39 13 q31 15 rfl rfl) q38 _ (Tropic.spot_intro q11 q39 15 q38 15 rfl rfl) q130 q77
     (@Tropic.Mag.twoMark q11 q2))) (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q131 :) :); have q135 := (Tropic.X.D.small q11 true q31 true q38 q134 (Tropic.X.NF.atom q11 q38) q132 :);
     have q138 := (Tropic.X.D.negate q11 true q31 q134 q137 q135 q136 :); have q258 := (fun (q64 : ¬Tropic.Cmp q11 q43 q31 (Tropic.Op.mul q11 q29 q27)) => have q229 := (Tropic.X.D.small _ true _ true _ _
     (@Tropic.X.NF.mul q11 q29 q27 _ _ _ q213 rfl (Tropic.X.NF.atom q11 q29) (Tropic.X.NF.atom q11 q27) q211) q64 :); have q233 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q31 false _ _ q221 q227)
     (Tropic.X.D.negate _ _ _ _ _ q229 q228) q232 :); have q251 := (Tropic.X.D.plus q11 true q31 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q140 q141) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q239 q125) q126
     (Tropic.X.D.plus _ _ _ _ _ _ q129 q138 q143) (Tropic.X.D.plus _ _ _ _ _ _ q195 q233 q242) q250 :); have q253 := (Tropic.X.D.doneNeg q11 true q31 q126 q71 q251 (Tropic.X.NF.atom q11 q31) q252 :);
     have q254 := (Tropic.X.D.good _ _ q67 _ _ q71 (Tropic.X.NF.atom q11 q31) q253 :); have q255 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q254 q124) q73 q252 :); have q256 := (Tropic.Step.sign_zero _ q67
     (Tropic.Op.maxY q11 q30 q66) q255 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q77 q256 :) :); have q260 := (fun (q63 : Tropic.Good q11 false false q27) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q258) q77 (@Tropic.Step.prod_right q11 q29 q27 _ rfl q63) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 13 q31 15 rfl rfl)
     (Classical.byContradiction q69) q14 q283 :); have q285 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q49) _ (Tropic.Mag.plus _ _ _ _ q267 _ q284) :); have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q39 q17 _
     (@Tropic.Mag.ofMul q11 q39 q29 _ (Tropic.spot_intro q11 q39 12 q29 15 rfl rfl) q27 _ (Tropic.spot_intro q11 q39 10 q27 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q39 14 _ 15 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q43 q31 _
     (Classical.byContradiction q258) q77))) _ (@Tropic.Mag.weak q11 q39 q17 q43 q31 _ (Tropic.spot_intro q11 q39 13 q31 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q39 14 _ 15 rfl rfl) (Classical.byContradiction q258) q77
     (Tropic.Mag.twoMark q11 q17)) :); have q300 := (fun (q289 : Tropic.Cmp q11 q43 q22 q12) => have q293 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 3 q22 15 rfl rfl) _ _
     (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) q289 q292 (Tropic.Mag.twoMark q11 q17) :); have q294 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q39 3 q22 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q268 _ q293)
     (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); have q295 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 11 q28 15 rfl rfl)
     (Classical.byContradiction q288) q14 q294 :); have q297 := (Tropic.Mag.plus _ _ _ _ q285 _ (Tropic.Mag.plus _ _ _ _ q295 _ q296) :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 10 q27 15 rfl rfl) _ _
     (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) q260 _ q297 (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q298) :) :);
     have q301 := (Tropic.Mag.weak q11 q39 q17 q43 q22 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q11 q39 3 q22 15 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q11 q39 4 q21 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q300) q292 (Tropic.Mag.twoMark q11 q17) :); have q302 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.cost_ub _ _ q300) q292 :); have q303 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q39 4 q21 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q302 (@Tropic.Mag.rightMark q11 q17 _ q16 q18) :); have q304 := (Tropic.Mag.plus _ _ _ _ q268 _
     (Tropic.Mag.plus _ _ _ _ q301 _ q303) :); have q305 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q39 3 q22 15 rfl rfl) _ q304 (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :);
     have q306 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 11 q28 15 rfl rfl) (Classical.byContradiction q288) q14 q305 :); have q307 := (Tropic.Mag.plus _ _ _ _ q285 _
     (Tropic.Mag.plus _ _ _ _ q306 _ q296) :); have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q39 10 q27 15 rfl rfl) _ _ (Tropic.spot_intro q11 q39 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) q260 _ q307
     (@Tropic.checked q11 q39 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q308) :)
   exact Classical.byContradiction q310)

/-- If gaining length, width also pays for aggregate price increases, even exactly. -/
theorem Tight.cash (hx : b.Tight x) (hy : b.Tight y) (h : b.length x < b.length y) :
    d.D (p.deck I) (y.lo ⊔ x.hi) - d.D (p.deck I) x.hi ≤ 2*y.lo.leak x.hi := by
  rw [← sub_nonpos]
  change b.excess x y ≤ 0
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val (length b y)
   let q6 := Scale.R.val (length b x)
   let q7 := q5 - q6
   let q8 := q7 + Scale.R.val (excess b x y / step b)
   let q9 := q8 - 0
   let q10 := max q9 0
   have q11 := Iff.mp (@RTrop.lt compileScale (length b x) (length b y)) h
   let q12 := Scale.R.val (excess b x y)
   let q13 := Scale.R.val (step b)
   let q14 := Tropic.Op.inv q4 q13
   let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q16 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q15
   have q17 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q12 _ _ _ 1 q16
   have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
   let q19 := q12 / q13
   have q20 := Tropic.X.NF.mul _ q12 _ q19 _ _ _ (Tropic.Op.divRow q4 q12 q13) (Tropic.X.NF.atom q4 q12) (Tropic.X.NF.atom q4 q14) q18
   let q25 := Tropic.Step.zero q4
   have q26 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   have q28 := fun (q24 : ¬Tropic.Good q4 true false q14) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q25 q13) q26 (@Iff.mp _ _
     (@Tropic.Step.inv_good q4 q13 q14 rfl _ _) (@Tropic.Step.sign_cover q4 q14 q24))
   let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) q15
   let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q30
   let q32 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q34
   have q36 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q35
   have q37 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q33 q36
   have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q37
   have q39 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q35 q31
   let q40 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q31 q35
   let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q32
   have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q40 q41
   have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q42
   let q44 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q35 q41
   let q45 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q40 q41
   have q46 := Tropic.X.NF.add q4 q7 q19 q8 q44 q31 q45 (@Eq.refl (Hy ℝ) q8) q38 q20 q43
   have q47 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q45
   have q48 := Tropic.X.NF.sub q4 q8 q25 q9 q45 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q45 (Tropic.Op.subRow q4 q8 q25) q46 (@Eq.refl (Hy ℝ) q25) q47
   have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q52
   have q54 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q53
   have q55 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q51 q54
   have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q53
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q50 q55 q56
   have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q57 q49 q54
   have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q10 q9) (Tropic.X.NF.atom q4 q10) q48 q58
   have q60 := Tropic.X.D.good _ true q7 false _ _ q59 (Tropic.Op.maxX q4 q9 q25)
   have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q34
   have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q62
   have q64 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q61 q63
   let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q30
   have q66 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q65 q62
   have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q64 q66
   let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q65 q62
   let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q32
   have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q68 q69
   have q71 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q67 q70
   have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) q65 q62 q31 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q62 q75 q63
   have q77 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q62 q69
   let q78 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q62 q69
   have q79 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) q68 q69 q31 q62 q78 q76 q77
   have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q51 q49 q81
   have q88 := fun (q86 : Tropic.Good q4 false false q7) => have q87 := (@Iff.mpr _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q5 q6) (Tropic.Step.of_zero q4 q7 true q86) :); (Iff.mp (Tropic.Op.ltNot q4 q6 q5) q11 q87 :)
   have q90 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val compileScale (length b y)) (XRTrop.val compileScale (length b x)) (Tropic.Op.subRow q4 q5 q6)
   have q91 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 14 rfl)
   let q92 := Tropic.Step.one q4
   have q93 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 6) (Ej 14) q92) (@Iff.refl _) q91
   have q94 := Tropic.Step.cmp_link q4 (Scale.v payScale) (Ej 14) q92 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q93)
   let q95 := Scale.v compileScale
   let q96 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q92) fun h => q7) }
   have q97 := Tropic.spot_intro q4 q96 1 q92 7 rfl rfl
   have q98 := Tropic.spot_intro q4 q96 2 q7 7 rfl rfl
   have q99 := Tropic.X.G.lower _ _ _ q90 rfl q88
   have q100 := Tropic.Mag.rootMark q4 q95
   have q101 := Tropic.Mag.weak q4 q96 q95 q95 q92 (Tropic.Pack.spot (Nat.pow 7 1)) q97 q7 (Tropic.Pack.spot (Nat.pow 7 2)) q98 q99 q94 q100
   have q103 := @Iff.mp _ (¬Tropic.Cmp q4 q95 q92 q10) (@Iff.refl _) (@bank _ qi1 _ _ _ qi2 _ _ qi3 _ _ hx hy)
   have q104 := Tropic.checked q4 q96 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q106 := fun (q1 : ¬excess b x y ≤ 0) => have q23 := (fun (q21 : ¬Tropic.Good q4 true false q12) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Tropic.Step.sign_cover q4 q12 q21)) :); have q29 := (Tropic.Step.prod_sign q4 q12 q14 q19
     (Tropic.Op.divRow q4 q12 q13) false false (Classical.byContradiction q23) (Classical.byContradiction q28) :); have q85 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 q10) => have q72 := (Tropic.X.D.small q4 true q7 true q10 q53
     (Tropic.X.NF.atom q4 q10) q2 :); have q74 := (Tropic.X.D.negate q4 true q7 q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q52) q72 q73 :); have q80 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.good q4 true q7 false q19 q31 q20 q29) (Tropic.X.D.plus _ _ _ _ _ _ q74 q60 q71) q79 :); have q83 := (Tropic.X.D.doneNeg q4 true q7 q78 q44 q80 q38 q82 :); have q84 := (@Iff.mpr _ (Tropic.Good q4 true true q7)
     (Tropic.Op.leSub q4 q5 q6) q83 :); (Iff.mp (Tropic.Op.ltNot q4 q6 q5) q11 q84 :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) q88 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _
     (Tropic.spot_intro q4 q96 0 q10 7 rfl rfl) (Classical.byContradiction q85) q88 (Tropic.Mag.twoMark q4 q95) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q96 0 q10 7 rfl rfl) _ _ q97 q103 q89 _
     (Tropic.Mag.plus _ _ _ _ q101 _ q102) q104 :); (Tropic.Mag.finish _ _ q105 :)
   exact Classical.byContradiction q106)

set_option maxHeartbeats 4000000 in
/-- Left-component containment up to action precision implies no extra length. -/
theorem Tight.absorb (hx : b.Tight x) (hy : b.Tight y)
    (h : activateScale.Tiny (y.lo.leak x.lo).val) :
    b.length y ≤ b.length x := by
  have g := hx.width hy
  unfold unit at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := length b x
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 14 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 8) (Ej 14) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v payScale) (Ej 14) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q9
   have q11 := Input.instLightGMarks z
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := Scale.R.val (length b y - q2) - Scale.R.val (Sub.leak y.lo x.hi / (step b / 2))
   let q14 := max q13 0
   let q15 := Tropic.Op.sub q5 (Scale.R.val (length b y)) (Scale.R.val q2)
   let q16 := Scale.R.val (step b)
   let q17 := Tropic.Op.mul q5 q15 q16
   let q18 := Tropic.Op.mul q5 q16 q14
   let q19 := Tropic.Step.cost q5 (Scale.v compileScale)
   let q20 := Tropic.Step.cost q5 (Scale.v (EjS 6))
   let q21 := Scale.R.val (Sub.leak y.lo x.lo)
   have q22 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 1
     (Ej 5) 13 rfl rfl
   have q23 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 0 q6 13 rfl rfl
   let q24 := Tropic.Mag.join q5 (Ej 0) (Scale.v compileScale)
   have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q24)
   have q26 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q23 (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q10) q25
   have q27 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20) (Tropic.fork q5 10
     (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q22 q10 q8 _ q26 q27
   let q31 := Tropic.Step.two q5
   have q33 := Tropic.Op.leSub q5 (Scale.R.val (length b y)) (Scale.R.val q2)
   have q38 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   have q40 := fun (q37 : Tropic.Good q5 false false q16) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q16) q38
     (Tropic.Step.of_zero q5 q16 true q37)
   have q46 := fun (q44 : ¬Tropic.Good q5 true false q16) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q16) q38
     (Tropic.Step.sign_cover _ _ q44)
   let q49 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) (Ej 6)) (Scale.v activateScale)
   have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q49)
   have q51 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q50)
   have q52 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 10
     (Tropic.Step.cost q5 (Ej 5)) 13 rfl rfl
   have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q51) _ (@Tropic.Mag.weak q5 _ q49 q31 _ _ q22 _ _ q52 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q5 q49))
   have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q23)) _ q53
   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q22 q10 q8 _ q54 (@Tropic.checked q5 _ _ 13 rfl rfl)
   have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) (Ej 6) q6) (@Iff.refl _) q56
   have q58 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 11
     (Ej 6) 13 rfl rfl
   have q59 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 12
     (Tropic.Step.cost q5 (Ej 6)) 13 rfl rfl
   have q60 := Tropic.Mag.weak _ _ _ q31 _ _ q58 _ _ q59 (Tropic.Step.cost_lb q5 (Ej 6)) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q5 q49)
   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q49 _ _ (@Tropic.spot_intro q5 _ 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q5 q49 _ _ q50)) _ q60
   have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q49 _ (@Tropic.Mag.ofOne q5 _ _ q23)) _ q61
   have q63 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20) (Tropic.fork q5 10
     (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))))) 13 rfl rfl
   have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q58 q57 q8 _ q62 q63
   have q65 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 8 rfl)
   have q66 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 6) (Ej 8) q6) (@Iff.refl _) q65
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 _ 13 rfl rfl) _ _ q23 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.rightMark q5 q49 _ _ (Tropic.Mag.rootMark q5 q49))
   have q68 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 13
     (Ej 8) 13 rfl rfl
   have q69 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20) (Tropic.fork q5 10
     (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) 13 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q68 q66 q8 _ q67 q69
   have q71 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q64) q70
   have q77 := fun (q75 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
   have q83 := fun (q74 : Tropic.Cmp q5 q31 q19 q6) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q19 13 rfl rfl) _ _ q23 q74 q77 (Tropic.Mag.twoMark q5 (Ej 0)) :); have q79 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ q78 :); have q80 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q19 13 rfl rfl) _ q79 (@Tropic.checked q5 _ _ 13 rfl rfl) :);
     have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q23 (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q10) q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q22 q10 q8 _ q81 q27 :); (Tropic.Mag.finish _ _ q82 :)
   have q84 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 7 q19 13 rfl rfl
   have q85 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 8
     (Scale.v compileScale) 13 rfl rfl
   have q86 := Tropic.Mag.weak _ _ _ q31 _ _ q84 _ _ q85 (Tropic.Step.cost_ub _ _ q83) q77 (Tropic.Mag.twoMark q5 q49)
   have q87 := Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.weak q5 _ q49 _ _ _ q85 q6 _ q23 (@And.left _ _ (EjS_cmp 5)) (@Tropic.Step.cmp_link q5 q31 q19 _ (Tropic.Step.cost_ub _ _ q83) q77) q51)
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q49 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ q87
   have q89 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q19 13 rfl rfl) _ q88 (@Tropic.checked q5 _ _ 13 rfl rfl)
   have q90 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 3 q15 13 rfl rfl
   have q95 := fun (q93 : ¬Tropic.Cmp q5 (Scale.v (EjS 6)) q6 q16) => @Iff.mp _ (¬¬Grow (Scale.v (EjS 6)) 1 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size z qi1 m p d b))) (@Iff.mpr _ _ (@Iff.refl _) q93)
   have q99 := fun (q97 : Tropic.Good q5 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q97)
   have q110 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 9 q20 13 rfl rfl
   have q111 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) 15
     (Scale.v (EjS 6)) 13 rfl rfl
   have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q122 (@Eq.refl Bool true)
   let q124 := Scale.R.val (Sub.leak y.lo x.hi)
   have q125 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q124 q21)) (Tropic.Op.leSub q5 q124 q21) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.leak_anti_right _ _ _ _ _ _ _ (@Sector.le _ _ _ _ x)))
   have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q127 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q128 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q127
   have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q126 q128
   have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q124 q21) (Tropic.X.NF.atom q5 q124) (Tropic.X.NF.atom q5 q21) q129
   have q131 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q122 rfl
   have q132 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q132 (@Eq.refl Bool true)
   have q134 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q135 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q131 q133 q134
   have q136 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q17 _ _ _ q130 q125) q135
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q139 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q138
   let q141 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val z.G 2)
   let q142 := q124 / Scale.R.val (step b / 2)
   let q143 := Tropic.Op.inv q5 q141
   have q144 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q145 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q124 _ _ _ 1 q144
   have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 (@Eq.refl Bool true)
   have q147 := Tropic.X.NF.mul _ q124 _ q142 _ _ _ (Tropic.Op.divRow q5 q124 q141) (Tropic.X.NF.atom q5 q124) (Tropic.X.NF.atom q5 q143) q146
   let q148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q150 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q151 := Tropic.Op.subRow q5 (Scale.R.val (length b y)) (Scale.R.val q2)
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q149
   have q154 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q153
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ q151 (Tropic.X.NF.atom q5 (Scale.R.val (length b y))) (Tropic.X.NF.atom q5 (Scale.R.val q2)) q154
   have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q148 q149
   have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q158 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q157 q153
   have q159 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q158 q156
   have q160 := Tropic.X.NF.sub q5 q15 q142 q13 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q148 q149) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q150) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q148
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q150) q149)) (Tropic.Op.subRow q5 q15 q142) q155 q147 q159
   have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q164 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q164)
   have q166 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q163 q165
   have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q162 q166 q165
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q161 q167 q165
   have q169 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q13) (Tropic.X.NF.atom q5 q14) q160 q168
   let q170 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q171 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q170
   have q172 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) _ _ _ 1 q171
   have q173 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q172 rfl
   have q174 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q164
   have q175 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q174
   have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
   have q177 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164))
   have q178 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q173 q176 q177
   have q179 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q144
   have q180 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q124 _ _ _ 1 q179
   have q181 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 (@Eq.refl Bool true)
   have q182 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164)))
   have q183 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q181 q178 q182
   have q184 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) (Scale.R.val q2) _ _ _ 1 q171
   have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 rfl
   have q186 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))))
   have q187 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q185 q183 q186
   have q188 := Tropic.X.NF.mul _ q16 _ (Tropic.Op.mul q5 q16 (Tropic.Op.sub q5 q14 q13)) _ _ _ rfl (Tropic.X.NF.atom q5 q16) q169 q187
   have q189 := Tropic.Step.prod_sign _ _ (Tropic.Op.sub q5 q14 q13) (Tropic.Op.mul q5 q16 (Tropic.Op.sub q5 q14 q13)) rfl _ false (Classical.byContradiction q46) (Tropic.Op.maxX q5 q13 (Tropic.Step.zero q5))
   have q190 := Tropic.Op.flipMul q5 q16 (Tropic.Op.inv q5 2) q141 (Tropic.Op.divRow q5 q16 2)
   have q191 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
   have q192 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q170
   have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q192 rfl
   have q194 := Tropic.X.NF.scale q5 q16 q141 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q170) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) q170) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q190 q191)
     (Tropic.X.NF.atom q5 q16) q193
   let q195 := Tropic.Op.mul q5 q141 q143
   have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q179 rfl
   have q197 := Tropic.X.NF.mul _ q141 _ q195 _ _ _ (@Eq.refl (Hy ℝ) q195) q194 (Tropic.X.NF.atom q5 q143) q196
   have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
   have q200 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q198 q199
   have q201 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q195 q6) q197 (Tropic.X.NF.one q5) q200
   have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 rfl
   have q203 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q204 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q124 _ _ _ 1 q203
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q204 (@Eq.refl Bool true)
   have q206 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))))
   have q207 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q202 q205 q206
   have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q192 rfl
   have q213 := fun (q208 : ¬Tropic.Cmp q5 q31 q16 q141) => have q210 := (Tropic.X.D.small q5 false q16 false q141 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) q170) q194 q208 :); have q211 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q210 q209) (Tropic.X.NF.atom q5 q16) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q16) q38
                                                                                   (Tropic.Step.of_zero q5 q16 true q211) :)
   have q214 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q213) q40
   have q215 := Tropic.Step.of_zero _ (Tropic.Op.mul q5 (Tropic.Op.sub q5 q195 q6) q127) true (Tropic.X.clearEq q5 q141 q143 q127 rfl q214)
   have q216 := Tropic.X.D.good _ _ q17 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q201 rfl q207) q215
   have q217 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
   have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q217 (@Eq.refl Bool true)
   have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q132 rfl
   have q220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q221 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q218 q219 q220
   have q223 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))))
   have q225 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q164))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q226 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q224 q225
   have q228 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170))
   have q229 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q223 q228
   have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q143 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q231 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q229 q230 q228
   have q232 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
   have q234 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q231 q232 q233
   have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q124 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q237 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170))
   have q238 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q236 q237
   have q239 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170))
   have q240 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q238 q239
   have q241 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) (Scale.R.val q2) _ _ _ 1 q192
   have q242 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q241 rfl
   have q243 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) _ _ _ 1 q192
   have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
   have q245 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170))
   have q246 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q242 q244 q245
   have q247 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q17) q155 (Tropic.X.NF.atom q5 q16) q246
   have q248 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (length b y)) (nat_lit 1) q170) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q250 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q2) (nat_lit 1) q170) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q251 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q249 q250 q248
   have q260 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 4 q16 13 rfl rfl
   have q261 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 2 q14 13 rfl rfl
   have q262 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => q14) fun h => q15)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h => q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v
     (EjS 6)))) }) 6 q18 13 rfl rfl
   have q268 := fun (q1 : ¬length b y ≤ q2) => have q36 := (fun (q32 : Tropic.Good q5 false false q15) => have q34 := (@Iff.mpr _ (Tropic.Good q5 true true q15) q33 (Tropic.Step.of_zero _ _ true q32) :); have q35 := (Iff.mpr
     (@RTrop.le compileScale (length b y) q2) q34 :); (q1 q35 :) :); have q43 := (fun (q41 : ¬Tropic.Good q5 true false q15) => have q42 := (Iff.mpr (@RTrop.le compileScale (length b y) q2) (@Iff.mpr _ _ q33
     (@Tropic.Step.sign_cover q5 q15 q41)) :); (q1 q42 :) :); have q47 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q43) (Classical.byContradiction q46) :); have q73 := (Tropic.X.G.lower _ _ q15
     (XRTrop.val compileScale (length b y - q2)) rfl q36 :); have q91 := (Tropic.Mag.weak q5 ({ base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2
                                                                                                  (fun h => q14) fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q16) fun h => q17) (Tropic.fork q5 6 (fun h => q18) fun h =>
                                                                                                  q19))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Scale.v compileScale) fun h => q20) (Tropic.fork q5 10 (fun h =>
     Tropic.Step.cost q5 (Ej 5)) fun h => Ej 6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Ej 6)) fun h => Ej 8) (Tropic.fork q5 14 (fun h => q21) fun h => Scale.v (EjS 6)))) }) q49 (Scale.v compileScale) q6
     (Tropic.Pack.spot (Nat.pow 13 0)) q23 q15 (Tropic.Pack.spot (Nat.pow 13 3)) q90 q73 q8 q89 :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q49 _ (@Tropic.Mag.ofOne q5 _ _ q23)) _ q91 :);
     have q104 := (Tropic.Mag.ofUnit _ _ q49 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q15 _ q90 q16 _ (@Tropic.spot_intro q5 _ 4 q16 13 rfl rfl) q17 _ (@Tropic.spot_intro q5 _ 5 q17 13 rfl rfl) rfl
     (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40))) :); have q120 := (fun (q48 : Tropic.Promo q5 true q17 q21) => have q72 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40) :);
     have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q5 _ q49 q31 q17 _ (@Tropic.spot_intro q5 _ 5 q17 13 rfl rfl) q21 _ (@Tropic.spot_intro q5 _ 14 q21 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48)
     (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40) (Tropic.Mag.twoMark q5 q49)) :); have q109 := (fun (q96 : Tropic.Cmp q5 q31 q20 q6) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 9 q20 13 rfl rfl) _ _ q23 q96 q99
     (Tropic.Mag.twoMark q5 q49) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q49 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ q100 :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 _ 9 q20 13 rfl rfl) _ q101 (@Tropic.checked q5 _ _ 13 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 4 q16 13 rfl rfl) (Classical.byContradiction q95) q8 q102 :);
     have q106 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q103 _ q105) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q21 13 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) h) q72 _ q106
     (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q107) :) :); have q112 := (Tropic.Mag.weak _ _ _ q31 _ _ q110 _ _ q111 (Tropic.Step.cost_ub _ _ q109) q99 (Tropic.Mag.twoMark q5 q49) :);
     have q113 := (Tropic.Mag.plus _ _ _ _ q112 _ (@Tropic.Mag.weak q5 _ q49 _ _ _ q111 q6 _ q23 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q31 q20 _ (Tropic.Step.cost_ub _ _ q109) q99)
     (@Tropic.Mag.rightMark q5 q49 _ _ q50)) :); have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q49 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q23))) _ q113 :); have q115 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 _ 9 q20 13 rfl rfl) _ q114 (@Tropic.checked q5 _ _ 13 rfl rfl) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q5 _ 4 q16 13 rfl rfl) (Classical.byContradiction q95) q8 q115 :);
     have q117 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q116 _ q105) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q21 13 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) h) q72 _ q117
     (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q118) :) :); have q121 := (Tropic.X.D.lack q5 q17 true q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q21) q120 :); have q140 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q121 q123) q136 q139 :);
     have q254 := (fun (q30 : ¬Tropic.Cmp q5 q31 q17 q18) => have q222 := (Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.mul q5 q16 q14 q18 _ _ _ rfl (Tropic.X.NF.atom q5 q16) (Tropic.X.NF.atom q5 q14) q176) q30 :);
     have q227 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q222 q223) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q216 q221) q226 :); have q235 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.good _ _ q17 false _ _ q188 q189) q227 q234 :); have q252 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q140 q235 q240) q247 q251 :); (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40
     (Tropic.Step.sign_zero _ _ q47 q252) :) :); have q256 := (fun (q29 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q254) (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40)
     (Tropic.Step.prod_right q5 q16 q14 q18 rfl q29) :); have q257 := (Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q15 _ q90 q16 _ (@Tropic.spot_intro q5 _ 4 q16 13 rfl rfl) q17 _
     (@Tropic.spot_intro q5 _ 5 q17 13 (@Eq.refl (Hy ℝ) q17) rfl) (@Eq.refl (Hy ℝ) q17) (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40))) :); have q258 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q5 _ q24 _ q6 _ q23 q15 _ q90 q73 q8 q25) _ q257 :); have q259 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q254) (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40) :);
     have q263 := (Tropic.Mag.ofMul _ _ _ _ q260 _ _ q261 _ _ q262 (@Eq.refl (Hy ℝ) q18) q259 :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q17 13 (@Eq.refl (Hy ℝ) q17) rfl) _ _ q262
     (Classical.byContradiction q254) (Tropic.Step.prod_nz _ _ _ _ rfl q36 q40) (Tropic.Mag.twoMark q5 q24) :); have q265 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q263) _ q264 :);
     have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q14 13 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) g) q256 _ (Tropic.Mag.plus _ _ _ _ q258 _ q265) (@Tropic.checked q5 _ _ 13 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q266) :)
   exact Classical.byContradiction q268)
