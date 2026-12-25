-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Traverse
public import OAI.NumberTheory.EllipticRank.SAM.SeedRay
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
open scoped Clock
variable {c : Clock G} {I D : NSA.Obj.{0}} {X Z : C.Obj}
variable {P p : ℝˢ} {h : G.R} {r : Rig I D c X Z} {F : X.Flag}

theorem legal_bare : Legal r.bare := by unfold Rig.bare; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (r.legal_shift J) a) (legal_auto (iconst r.B 0) J)) (legal_auto fullP J)

private theorem next_pay (v : OK c P) (L : r.Laser P p h)
    (f : F.Within 0 1) {A : NSA.Obj.{0}} [G.Small A]
    (y : r.A ⟶ᵢ A) (p : IPred r.A) (i : I)
    (hy : ∀ a, a ∈ p → ∀ b, b ∈ p → |r.x a i - r.x b i| ≤ P⁻¹ → y a = y b) :
    r.sx.toll F y p ≤ r.fee (seedRay c P i) F := by
  have room := v.initial_room
  have pose := v.pose i
  have b := r.sx.price_toll F y f p (r.read (seedRay c P i))
    (n:=c.M^2) (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Tropic.Step.two q5
                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q8 := Tropic.Step.one q5
                    have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                    have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                    have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                    have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :);
                      (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                    have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                    have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                    have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                    let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                    let q22 := q21 ^ 2
                    let q23 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G))) (Tropic.fork q5 4 (Tropic.fork q5 3
                      (fun h => q2) fun h => q21) (Tropic.fork q5 5 (fun h => q22) fun h => Tropic.Step.cost q5 q21)) }
                    have q24 := Tropic.spot_intro q5 q23 1 (Scale.v G) 15 rfl rfl
                    have q25 := Tropic.spot_intro q5 q23 2 (Tropic.Step.cost q5 (Scale.v G)) 15 rfl rfl
                    let q26 := Tropic.Mag.join q5 q21 (Scale.v G)
                    have q27 := Tropic.Mag.weak _ _ _ q6 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q5 q26)
                    have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q27
                    have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 15 rfl rfl))) _ q28
                    have q30 := @Iff.mp _ (¬Tropic.Cmp q5 q21 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                    have q31 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                    have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ q24 q30 q19 _ q29 q31
                    have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl)
                    have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q21 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                    have q35 := Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34)
                    have q36 := Tropic.Mag.ofMul q5 q23 q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q22
                      (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Tropic.Op.powTwo q5 q21) q35
                    have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q33) _ (Tropic.Mag.ofUnit _ _ q26 _ q36)
                    have q38 := Tropic.spot_intro q5 q23 6 (Tropic.Step.cost q5 q21) 15 rfl rfl
                    have q39 := Tropic.Mag.leftMark q5 q26 q21 (Scale.v G) (Tropic.Mag.rootMark q5 q26)
                    have q40 := Tropic.Mag.marked q5 q23 q26 q21 (Tropic.Pack.spot (Nat.pow 15 6)) q38 q39
                    have q41 := Tropic.Mag.times q5 q23 q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q40 2
                    have q44 := Tropic.Op.aliasEq q5 q2 q22 (Cash.NSARules.nat_pow (Clock.M c) 2)
                    have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                    have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                    have q47 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 1 q10
                    have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                    have q49 := Tropic.X.NF.mul _ q21 q21 q22 _ _ _ (Tropic.Op.powTwo q5 q21) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q21) q48
                    let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                    have q51 := Tropic.X.NF.scale q5 q22 q2 q50 q50 0 1 0 0 (@Eq.refl Bool true) q44 q49 q46
                    have q54 := fun (q43 : ¬Tropic.Cmp q5 q6 q22 q2) => have q52 := (Tropic.X.D.small q5 false q22 false q2 q50 q51 q43 :);
                      (Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.X.D.donePos _ _ _ _ q52 q49) :)
                    have q57 := fun (q42 : ¬Tropic.Cmp q5 q6 q2 q22) => have q55 := (Tropic.X.D.small q5 false q2 false q22 q50 q49 q42 :);
                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35 (Tropic.X.D.donePos _ _ _ _ q55 q51) :)
                    have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35
                    have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Classical.byContradiction q57) q58 (Tropic.Mag.twoMark q5 q26)
                    have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q23 q26 _ (@Tropic.Mag.weak q5 q23 q26 q6 q21 _ (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) _ _ q38 (@Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34)
                      (Tropic.Mag.twoMark q5 q26)) 2) _ q59
                    have q61 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q41 _ q60)
                    have q64 := fun (q1 : ¬Scale.Mod G q2) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) q1 q19 _ q61
                      (@Tropic.checked q5 q23 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q62) :)
                    exact Classical.byContradiction q64)) (k:=c.M) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 : (Hy ℝ) := hnatCast (Clock.M c)
                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                        let q6 := Tropic.Step.one q5
                                                                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                        let q10 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v G) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                          (Scale.v G)) (Tropic.fork q5 3 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }
                                                                        have q11 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 (Scale.v G)) 7 rfl rfl
                                                                        have q12 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 (Scale.v G))
                                                                        let q13 := Tropic.Step.two q5
                                                                        have q14 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q5 (Scale.v G))
                                                                          (Tropic.Step.cmp_z _ _ _ _ q9) q12
                                                                        have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 _
                                                                          (@Tropic.Mag.rootMark q5 _))) _ q14
                                                                        have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q15
                                                                        have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                                        have q18 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                        have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) q17 q8 _ q16 q18
                                                                        have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q2 q6) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                                        have q21 := Tropic.spot_intro q5 q10 4 (Tropic.Step.cost q5 q2) 7 rfl rfl
                                                                        have q22 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q20) q12
                                                                        have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q10 _ q2 _ (@Tropic.spot_intro q5 q10 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _
                                                                          (@Tropic.Mag.rootMark q5 _))) _ q22
                                                                        have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q10 _ _ (@Tropic.Mag.ofOne q5 q10 _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl))) _ q23
                                                                        have q27 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _
                                                                          (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl) q1 q8 _ q24 (@Tropic.checked q5 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q25) :)
                                                                        exact Classical.byContradiction q27))
    (fun _ => room.cap (L.safe pose _))
    (fun a ha b hb hw hz => hy a ha b hb (by
      simp only [Rig.read_eq] at hw hz
      exact abs_sub_le_iff.mpr
        ⟨v.resolution i (L.page a) (L.page b) hw, v.resolution i (L.page b) (L.page a) hz⟩))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         have q3 := Tropic.Step.inv_good ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast (Clock.M c)) ((hnatCast (Clock.M c))⁻¹) rfl true false
         have q4 := fun (q1 : ¬0 ≤ unit c) => q1 (Iff.mpr q3 (trop_hnatCast (Clock.M c)))
         exact Classical.byContradiction q4)) (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                   have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 0
                                                     (Tropic.Step.one q4) 9 rfl rfl
                                                   have q8 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                   have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast
                                                     (Clock.M c)) }) 2 (hnatCast (Clock.M c)) 9 rfl rfl
                                                   have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast
                                                     (Clock.M c)) }) 1 ((hnatCast (Clock.M c))⁻¹) 9 rfl rfl
                                                   have q12 := Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Hy ℝ) ((hnatCast (Clock.M c))⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                   have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                                                   have q14 := Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.strong q4 _ _ _ _ _ q7 _ _ q10 q9 q6)
                                                   have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q8 2) _ q14
                                                   have q16 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) })
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                   have q18 := fun (q1 : ¬Scale.Mod G (unit c)) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q11 q1 q6 _ q15 q16 :); (Tropic.Mag.finish _ _ q17 :)
                                                   exact Classical.byContradiction q18))
    (L.warm room pose) (L.cold room pose)
  rw [show G.res (unit c)*G.res c.M = 1 by
      rw [←Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                              have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 0
                                (Tropic.Step.one q4) 9 rfl rfl
                              have q8 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q7)
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                              have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 2 (hnatCast
                                (Clock.M c)) 9 rfl rfl
                              have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 1 ((hnatCast
                                (Clock.M c))⁻¹) 9 rfl rfl
                              have q12 := Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Hy ℝ) ((hnatCast (Clock.M c))⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q9)
                              have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                              have q14 := Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.strong q4 _ _ _ _ _ q7 _ _ q10 q9 q6)
                              have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q8 2) _ q14
                              have q16 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 0))))))) 9 rfl rfl
                              have q18 := fun (q1 : ¬Scale.Mod G (unit c)) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q11 q1 q6 _ q15 q16 :); (Tropic.Mag.finish _ _ q17 :)
                              exact Classical.byContradiction q18)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Hy ℝ) := hnatCast (Clock.M c)
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 := Tropic.Step.one q5
                                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                         let q10 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v G) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                           (Scale.v G)) (Tropic.fork q5 3 (fun h => q2) fun h => Tropic.Step.cost q5 q2)) }
                                                                         have q11 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 (Scale.v G)) 7 rfl rfl
                                                                         have q12 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 (Scale.v G))
                                                                         let q13 := Tropic.Step.two q5
                                                                         have q14 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q5 (Scale.v G))
                                                                           (Tropic.Step.cmp_z _ _ _ _ q9) q12
                                                                         have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 _
                                                                           (@Tropic.Mag.rootMark q5 _))) _ q14
                                                                         have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q15
                                                                         have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                                         have q18 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                         have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 (Scale.v G) 7 rfl rfl) q17 q8 _ q16 q18
                                                                         have q20 := Tropic.spot_intro q5 q10 4 (Tropic.Step.cost q5 q2) 7 rfl rfl
                                                                         have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q2 q6) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                                         have q22 := Tropic.Mag.weak q5 q10 (Tropic.Mag.join q5 q2 (Scale.v G)) q13 q2 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl)
                                                                           (Tropic.Step.cost q5 q2) (Tropic.Pack.spot (Nat.pow 7 4)) q20 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q21) q12
                                                                         have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q10 _ q2 _ (@Tropic.spot_intro q5 q10 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _
                                                                           (@Tropic.Mag.rootMark q5 _))) _ q22
                                                                         have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q10 _ _ (@Tropic.Mag.ofOne q5 q10 _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl))) _ q23
                                                                         have q27 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 7 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q10 3 q2 7 rfl rfl) q1 q8 _ q24 (@Tropic.checked q5 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q25) :)
                                                                         exact Classical.byContradiction q27)),unit,inv_mul_cancel₀ (by 
                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (hnatCast (Clock.M c)) 0))
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         have q4 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (hnatCast (Clock.S c)) (hnatCast (Clock.M c))
                                                                           (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 })) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                                         have q5 := @Iff.mpr _ (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } false false (hnatCast (Clock.M c))) q2
                                                                           (Tropic.Step.cmp_z _ _ _ _ q4)
                                                                         have q6 := fun (q1 : @Not (@Ne (NSA.Obj.El (fixed ℝ)) (hnatCast (Clock.M c)) 0)) => q1 q5
                                                                         exact Classical.byContradiction q6)),Scale.res_one],
    one_mul] at b
  exact b

set_option maxHeartbeats 4000000 in
/-- Charge binary retention split on good domain to max coordinate
fee, times time and state costs. Telescope toll of reading current state. -/
private theorem reads_pay (v : OK c P) (L : r.Laser P p h)
    (f : F.Within 0 1) (d : D) (q : G.R) (qn : 0 ≤ q)
    (bound : ∀ i, r.fee (seedRay c P i) F ≤ q) :
    r.sx.mass F L.good ≤ r.sx.mass F (L.good ∩ₚ L.θ d) +
      r.sx.mass F (L.good ∩ₚ ¬ₚ(L.θ d)) + G.res P^2 * q := by
  obtain ⟨A,_,s,n,ac,nc,start,step,last⟩ := L.reads d
  have : G.Small A := ⟨inferInstance,by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 : (Hy ℝ) := hnatCast (hcard A)
                                         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                         let qq6 := Tropic.Step.two qq5
                                         have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let qq8 := Tropic.Step.one qq5
                                         have qq10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                         have qq11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq10 rfl
                                         have qq12 := Tropic.X.NF.scale qq5 qq8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) 0 2 1 0 rfl (Tropic.Op.castRow qq5 2) (Tropic.X.NF.one qq5) qq11
                                         have qq15 := fun (qq3 : ¬Tropic.Cmp qq5 qq6 2 qq8) => have qq9 := (Tropic.X.D.small _ false _ false qq8 _ (Tropic.X.NF.one qq5) qq3 :); have qq13 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq9 qq11) qq12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq13) :)
                                         have qq18 := fun (qq16 : Tropic.Good qq5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq16)
                                         have qq19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq15) qq18
                                         have qq22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let qq24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                         have qq25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq24)
                                         have qq26 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq23 qq25
                                         have qq27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq2 P) (Tropic.X.NF.atom qq5 qq2) (Tropic.X.NF.atom qq5 P) qq26
                                         have qq28 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 P)) (Tropic.Op.leSub qq5 qq2 P) ac
                                         have qq29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have qq30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
                                         have qq31 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq29 qq23 qq30
                                         have qq32 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq2 _ _ _ qq27 qq28) qq31
                                         have qq33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) qq24)
                                         have qq34 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq23 qq33
                                         have qq36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         let qq43 : (Tropic.Basis qq5) := { base := 7, env := Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq2) fun h => P) }
                                         have qq46 := Tropic.checked qq5 qq43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 1)))))) 7 rfl rfl
                                         have qq48 := fun (qq1 : ¬Scale.Mod G qq2) => have qq40 := (fun (qq20 : ¬Tropic.Promo qq5 true qq2 P) => have qq21 := (Tropic.X.D.lack qq5 qq2 true P (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5)
                                           (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 P) qq20 :); have qq35 := (Tropic.X.D.plus _ _ _ _ _ _
                                           (Tropic.X.D.negate _ _ _ _ _ qq21 qq22) qq32 qq34 :); have qq37 := (Tropic.X.D.doneNeg _ _ _ _ _ qq35 (Tropic.X.NF.atom qq5 qq2) qq36 :); have qq38 := (Tropic.Step.sign_zero qq5 qq2
                                           (Cash.NSARules.nat_nonneg (hcard A)) qq37 :); (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1 qq38 :) :); have qq41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq40) :);
                                           have qq42 := (Tropic.Step.cmp_link _ qq6 _ _ qq41 (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) :); have qq44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq43 2 P 7 rfl rfl) _ _
                                           (Tropic.spot_intro qq5 qq43 0 qq8 7 rfl rfl) (OK.modG v) qq42 (Tropic.Mag.rootMark qq5 (Scale.v G)) :); have qq45 := (Tropic.Mag.weak _ _ _ qq6 _ _ (Tropic.spot_intro qq5 qq43 1 qq2 7 rfl rfl) _ _
                                           (Tropic.spot_intro qq5 qq43 2 P 7 rfl rfl) qq41 (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro qq5 qq43 0 qq8 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq43 1 qq2 7 rfl rfl) qq1 qq19 _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45) qq46 :); (Tropic.Mag.finish _ _ qq47 :)
                                         exact Classical.byContradiction qq48)⟩
  have : G.Small (HFin n) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   let qq2 : (Hy ℝ) := hnatCast n
                                                   have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                   let qq6 := Tropic.Step.two qq5
                                                   have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let qq8 := Tropic.Step.one qq5
                                                   have qq10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                                   have qq11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq10 rfl
                                                   have qq12 := Tropic.X.NF.scale qq5 qq8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (@Cash.Proof.leaf (Hy ℝ)
                                                     (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) 0 2 1 0 rfl (Tropic.Op.castRow qq5 2) (Tropic.X.NF.one qq5) qq11
                                                   have qq15 := fun (qq3 : ¬Tropic.Cmp qq5 qq6 2 qq8) => have qq9 := (Tropic.X.D.small _ false _ false qq8 _ (Tropic.X.NF.one qq5) qq3 :); have qq13 := (Tropic.X.D.donePos _ _ _ _
                                                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq9 qq11) qq12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq13) :)
                                                   have qq18 := fun (qq16 : Tropic.Good qq5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq16)
                                                   have qq19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq15) qq18
                                                   have qq22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩)
                                                     (⟨0, 1, 0⟩) rfl
                                                   have qq23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩)
                                                     (⟨1, 0, 0⟩) rfl
                                                   let qq24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                                                   have qq25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq24)
                                                   have qq26 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq23 qq25
                                                   have qq27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq2 P) (Tropic.X.NF.atom qq5 qq2) (Tropic.X.NF.atom qq5 P) qq26
                                                   have qq28 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 P)) (Tropic.Op.leSub qq5 qq2 P) nc
                                                   have qq29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have qq30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
                                                   have qq31 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq29 qq23 qq30
                                                   have qq32 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq2 _ _ _ qq27 qq28) qq31
                                                   have qq33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) qq24)
                                                   have qq34 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq23 qq33
                                                   have qq36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let qq43 : (Tropic.Basis qq5) := { base := 7, env := Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq2) fun h => P) }
                                                   have qq46 := Tropic.checked qq5 qq43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                   have qq48 := fun (qq1 : ¬Scale.Mod G qq2) => have qq40 := (fun (qq20 : ¬Tropic.Promo qq5 true qq2 P) => have qq21 := (Tropic.X.D.lack qq5 qq2 true P (@Cash.Proof.leaf (Hy ℝ)
                                                     (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 P) qq20 :);
                                                     have qq35 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq21 qq22) qq32 qq34 :); have qq37 := (Tropic.X.D.doneNeg _ _ _ _ _ qq35 (Tropic.X.NF.atom qq5 qq2) qq36 :);
                                                     have qq38 := (Tropic.Step.sign_zero qq5 qq2 (Cash.NSARules.nat_nonneg n) qq37 :); (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1 qq38 :) :); have qq41 := (Tropic.Step.promo_cmp _ _ _ _
                                                     (Classical.byContradiction qq40) :); have qq42 := (Tropic.Step.cmp_link _ qq6 _ _ qq41 (Tropic.Step.cmp_z qq5 (Scale.v G) qq2 qq8 qq1) :); have qq44 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro qq5 qq43 2 P 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq43 0 qq8 7 rfl rfl) (OK.modG v) qq42 (Tropic.Mag.rootMark qq5 (Scale.v G)) :);
                                                     have qq45 := (Tropic.Mag.weak _ _ _ qq6 _ _ (Tropic.spot_intro qq5 qq43 1 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq43 2 P 7 rfl rfl) qq41 (Tropic.Step.cmp_z qq5
                                                     (Scale.v G) qq2 qq8 qq1) (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq43 0 qq8 7 rfl rfl) _ _
                                                     (Tropic.spot_intro qq5 qq43 1 qq2 7 rfl rfl) qq1 qq19 _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45) qq46 :); (Tropic.Mag.finish _ _ qq47 :)
                                                   exact Classical.byContradiction qq48))
  apply (r.sx.terminal F (s n) f _ _ last).trans
  refine add_le_add le_rfl ?_
  rw [pow_two,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show G.res (hcard (HFin n)) ≤ G.res P by
    rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                      let qq2 : (Hy ℝ) := hnatCast n
                      let qq3 := Scale.res G qq2
                      let qq4 := Scale.res G P
                      have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                      let qq8 := Scale.R.val qq3
                      let qq9 := Scale.R.val qq4
                      let qq10 := Tropic.Op.sub qq7 qq8 qq9
                      let qq11 := P - qq9
                      let qq12 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                      have qq13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                      let qq15 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq14
                      have qq16 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq15
                      have qq17 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq13 qq16
                      have qq18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq2 P) (Tropic.X.NF.atom qq7 qq2) (Tropic.X.NF.atom qq7 P) qq17
                      have qq19 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq2 P)) (Tropic.Op.leSub qq7 qq2 P) nc
                      have qq20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq21 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
                      have qq22 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq20 qq13 qq21
                      have qq23 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq10 _ _ _ qq18 qq19) qq22
                      let qq25 := qq2 - qq8
                      let qq27 := Tropic.Step.one qq7
                      let qq29 := Tropic.Step.two qq7
                      have qq30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have qq32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                      have qq33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq32 rfl
                      have qq34 := Tropic.X.NF.scale qq7 qq27 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨2, 0, 0⟩)
                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) 0 2 1 0 rfl (Tropic.Op.castRow qq7 2) (Tropic.X.NF.one qq7) qq33
                      have qq37 := fun (qq28 : ¬Tropic.Cmp qq7 qq29 2 qq27) => have qq31 := (Tropic.X.D.small _ false _ false qq27 _ (Tropic.X.NF.one qq7) qq28 :); have qq35 := (Tropic.X.D.donePos _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq31 qq33) qq34 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq35) :)
                      have qq40 := fun (qq38 : Tropic.Good qq7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq38)
                      have qq41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq37) qq40
                      let qq45 : (Tropic.Basis qq7) := { base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq11) (Tropic.fork qq7 1 (fun h => qq27) fun h => qq10)) (Tropic.fork qq7 3 (fun h => qq25) (Tropic.fork qq7 4
                        (fun h => qq2) fun h => qq8)) }
                      let qq50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                      let qq51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq50
                      have qq53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let qq57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                      have qq58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq51
                      let qq60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq57
                      let qq61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq57
                      have qq62 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq51 qq61 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq51 qq58 qq59
                      have qq63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq8 qq9) (Tropic.X.NF.atom qq7 qq8) (Tropic.X.NF.atom qq7 qq9) qq62
                      have qq65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq60
                      let qq67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq50
                      have qq68 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq51 qq67 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq60 qq65 qq66
                      let qq70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq12
                      have qq71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq70
                      have qq72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq58 qq71
                      let qq73 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq70
                      have qq74 := Tropic.X.NF.sub qq7 P qq9 qq11 qq70 qq61 qq73 (Tropic.Op.subRow qq7 P qq9) (Tropic.X.NF.atom qq7 P) (Tropic.X.NF.atom qq7 qq9) qq72
                      have qq75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq76 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq58 qq75 qq21
                      let qq77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq12
                      have qq79 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq7 _ qq2 _ _ _ qq18 qq19) qq22
                      let qq80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq14
                      have qq81 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq80 qq61
                      let qq82 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq80
                      have qq83 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq82
                      have qq84 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq81 qq75 qq83
                      have qq85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq80
                      have qq86 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq58 qq85
                      have qq88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq94 := Tropic.Op.impApp _ _ (@Scale.res_approx G P) (OK.modG v)
                      have qq95 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq27 qq11) (@Iff.refl _) qq94
                      have qq106 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val G qq3) (XRTrop.val G qq4) (Tropic.Op.subRow qq7 qq8 qq9)
                      have qq107 := Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl
                      have qq108 := Tropic.spot_intro qq7 qq45 2 qq10 7 rfl rfl
                      have qq110 := Tropic.Mag.rootMark qq7 (Scale.v G)
                      have qq115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq65 qq16
                      let qq116 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq15 qq67
                      have qq117 := Tropic.X.NF.sub qq7 qq2 qq8 qq25 qq15 qq51 qq116 (Tropic.Op.subRow qq7 qq2 qq8) (Tropic.X.NF.atom qq7 qq2) (Tropic.X.NF.atom qq7 qq8) qq115
                      have qq120 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq15 qq61
                      have qq121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77
                      let qq122 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq15
                      let qq123 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77
                      have qq124 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq122 qq123
                      have qq125 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq120 qq121 qq124
                      have qq126 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq61
                      have qq127 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq15 qq80 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq61 qq88 qq126
                      have qq128 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq67
                      have qq129 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77 qq70 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq67 qq75 qq128
                      have qq130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq67
                      let qq131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq67
                      have qq132 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq80 qq70 qq122 qq123 qq61 qq67 qq131 qq127 qq129 qq130
                      have qq134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq135 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq134 qq65 qq21
                      have qq141 := Tropic.checked qq7 qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                      have qq143 := fun (qq1 : ¬qq3 ≤ qq4) => have qq56 := (fun (qq54 : ¬Tropic.Good qq7 true false qq10) => qq1 (@Iff.mpr _ _ (@RTrop.le G qq3 qq4) (@Iff.mpr _ _ (Tropic.Op.leSub qq7 qq8 qq9)
                        (@Tropic.Step.sign_cover qq7 qq10 qq54))) :); have qq64 := (Tropic.X.D.good _ _ qq2 _ _ _ qq63 (Classical.byContradiction qq56) :); have qq99 := (fun (qq26 : ¬Tropic.Cmp qq7 (Scale.v G) qq2 qq27) => have qq49 := (fun
                        (qq43 : Tropic.Promo qq7 true qq2 qq8) => have qq44 := (Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq43) (Tropic.Step.cmp_z _ _ _ _ qq26) :); have qq46 := (Tropic.Mag.weak qq7 qq45 (Scale.v G)
                        (Scale.v G) qq8 (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro qq7 qq45 5 qq8 7 rfl rfl) qq27 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl) (Tropic.X.G.upper _ _ _
                        (XRTrop.val G qq3) rfl) qq44 (Tropic.Mag.rootMark qq7 (Scale.v G)) :); have qq47 := (Tropic.Mag.weak _ _ _ qq29 _ _ (Tropic.spot_intro qq7 qq45 4 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq45 5 qq8 7 rfl rfl)
                        (Tropic.Step.promo_cmp _ _ _ _ qq43) (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq27 7 rfl rfl) _ _
                        (@Tropic.spot_intro qq7 _ 4 qq2 7 rfl rfl) qq26 qq41 _ (Tropic.Mag.plus _ _ _ _ qq46 _ qq47) (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq48 :) :);
                        have qq52 := (Tropic.X.D.lack qq7 qq2 true qq8 qq51 (Tropic.X.NF.atom qq7 qq8) qq49 :); have qq69 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq52 qq53) qq64 qq68 :); have qq91 := (fun
                        (qq42 : ¬Tropic.Promo qq7 true qq2 qq11) => have qq78 := (Tropic.X.D.negate qq7 true qq2 qq73 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq77) (Tropic.X.D.lack qq7 qq2 true qq11 qq73 qq74 qq42) qq76 :);
                        have qq87 := (Tropic.X.D.plus qq7 true qq2 qq60 qq82 qq80 qq69 (Tropic.X.D.plus _ _ _ _ _ _ qq79 qq78 qq84) qq86 :); have qq89 := (Tropic.X.D.doneNeg _ _ _ _ _ qq87 (Tropic.X.NF.atom qq7 qq2) qq88 :);
                        have qq90 := (Tropic.Step.sign_zero qq7 qq2 (Cash.NSARules.nat_nonneg n) qq89 :); (Tropic.Step.cmp_z _ _ _ _ qq26 qq90 :) :); have qq92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq91) :);
                        have qq93 := (Tropic.Step.cmp_link _ qq29 _ _ qq92 (Tropic.Step.cmp_z _ _ _ _ qq26) :); have qq96 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) _ _
                        (Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl) qq95 qq93 :); have qq97 := (Tropic.Mag.weak _ _ _ qq29 _ _ (Tropic.spot_intro qq7 qq45 4 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) qq92
                        (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq27 7 rfl rfl) _ _
                        (@Tropic.spot_intro qq7 _ 4 qq2 7 rfl rfl) qq26 qq41 _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq97) (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq98 :) :); have qq100 := (Tropic.Op.impApp _ _
                        (@Scale.res_approx G qq2) (Classical.byContradiction qq99) :); have qq101 := (@Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq27 qq25) (@Iff.refl _) qq100 :); have qq104 := (fun (qq102 : Tropic.Good qq7 false false qq10) =>
                        have qq103 := (@Iff.mpr _ (Tropic.Good qq7 true true qq10) (Tropic.Op.leSub qq7 qq8 qq9) (Tropic.Step.of_zero _ _ true qq102) :); (qq1 (Iff.mpr (@RTrop.le G qq3 qq4) qq103) :) :);
                        have qq109 := (Tropic.X.G.lower _ _ _ qq106 rfl qq104 :); have qq111 := (Tropic.Mag.weak qq7 qq45 (Scale.v G) (Scale.v G) qq27 (Tropic.Pack.spot (Nat.pow 7 1)) qq107 qq10 (Tropic.Pack.spot
                        (Nat.pow 7 2)) qq108 qq109 qq41 qq110 :); have qq114 := (fun (qq24 : Tropic.Promo qq7 false qq10 qq25) => have qq105 := (Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq24) qq104 :);
                        have qq112 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq108 _ _ (Tropic.spot_intro qq7 qq45 3 qq25 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq24) qq104 (Tropic.Mag.twoMark qq7 (Scale.v G)) :);
                        have qq113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 3 qq25 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 1 _ 7 rfl rfl) qq101 qq105 _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq112)
                        (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq113 :) :); have qq118 := (Tropic.X.D.lack qq7 qq10 false qq25 qq116 qq117 qq114 :); have qq138 := (fun (qq5 : ¬Tropic.Promo qq7 true qq10 qq11) =>
                        have qq119 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq74 qq5) qq76 :); have qq133 := (Tropic.X.D.plus _ _ _ _ _ _ qq23 (Tropic.X.D.plus _ _ _ _ _ _ qq118 qq119 qq125) qq132 :);
                        have qq136 := (Tropic.X.D.doneNeg qq7 true qq10 qq131 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq51) qq133 qq63 qq135 :); have qq137 := (@Iff.mpr _ (Tropic.Good qq7 true true qq10)
                        (Tropic.Op.leSub qq7 qq8 qq9) qq136 :); (qq1 (Iff.mpr (@RTrop.le G qq3 qq4) qq137) :) :); have qq139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq138) :);
                        have qq140 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq108 _ _ (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) qq139 qq104 (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq142 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) _ _ qq107 qq95 (Tropic.Step.cmp_link _ qq29 _ _ qq139 qq104) _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq140) qq141 :); (Tropic.Mag.finish _ _ qq142 :)
                      exact Classical.byContradiction qq143))
    (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                     let qq2 := Scale.res G P
                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                     let qq5 := Tropic.Step.one qq4
                     have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have qq7 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => 2) fun h => qq5) (Tropic.fork qq4 2 (fun h => Tropic.Op.sub qq4 2 (Scale.R.val qq2)) fun h =>
                       Scale.R.val qq2) }) 0 2 11 rfl rfl
                     have qq8 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => 2) fun h => qq5) (Tropic.fork qq4 2 (fun h => Tropic.Op.sub qq4 2 (Scale.R.val qq2)) fun h =>
                       Scale.R.val qq2) }) 1 qq5 11 rfl rfl
                     have qq9 := Tropic.Lin.rscale _ _ _ _ qq7 _ _ qq8 _ _ (Tropic.Op.castRow qq4 2)
                     have qq10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) _ _ qq7 (Tropic.Op.subRow qq4 2 (Scale.R.val qq2))
                     have qq11 := Tropic.Lin.ofZero _ _ true qq5 _ (Tropic.Lin.rzPlus _ _ _ qq9 _ qq10)
                     have qq14 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => 2) fun h => qq5) (Tropic.fork qq4 2 (fun h => Tropic.Op.sub qq4 2 (Scale.R.val qq2)) fun h => Scale.R.val qq2) }) 3
                       (Scale.R.val qq2) 11 rfl rfl
                     have qq16 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val qq2)) (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.R.val qq2))) (Tropic.Op.leSub qq4 2 (Scale.R.val qq2)) (Iff.mp
                       (@RTrop.le G 2 qq2) (And.left (OK.res v)))
                     have qq17 := Tropic.spot_intro qq4 ({ base := 11, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => 2) fun h => qq5) (Tropic.fork qq4 2 (fun h => Tropic.Op.sub qq4 2 (Scale.R.val qq2)) fun h => Scale.R.val qq2) }) 2
                       (Tropic.Op.sub qq4 2 (Scale.R.val qq2)) 11 rfl rfl
                     have qq20 := fun (qq1 : ¬0 ≤ qq2) => have qq13 := (fun (qq12 : Tropic.Good qq4 true false (Scale.R.val qq2)) => qq1 (@Iff.mpr _ _ (@RTrop.le G _ qq2) qq12) :); have qq15 := (Tropic.Lin.ofGood _ _ true qq5 true _ _ qq14
                       (Tropic.Step.sign_cover _ _ qq13) :); have qq18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) qq15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                       (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq17 qq16) :); (Tropic.Lin.finish qq4 ({ base := 11, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => 2) fun h => qq5) (Tropic.fork qq4 2 (fun h => Tropic.Op.sub qq4 2
                                                                            (Scale.R.val qq2)) fun h => Scale.R.val qq2) }) true qq5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ qq11 _ qq18) 1 (@Tropic.checked qq4 _ _ 11 rfl rfl) (Tropic.Step.pos_one qq4) :)
                     exact Classical.byContradiction qq20)) qn))
  have t := (show Legal (fun i => r.sx.toll F (s i) L.good) by (rename_i p4_1; exact fun I_1 => plot_fun fun J r_1 x a => (Plot.app (Plot.app (Plot.app (Plot.app (Screen.legal_toll r.sx J) (legal_auto F J) :) (plot_proof fun i => p4_1) :)
                                                                                                                             (Plot.app (legal_ieval_const s J) a :) :) (legal_auto L.good J) :))).sum_step n
  rw [r.sx.toll_constant _ _ f _ start,sub_zero] at t
  rw [←t, ←Scale.sum_const]
  (suffices qqq0 : ∀ (i : NSA.Obj.El (HFin n)), @LE.le (Scale.R G) _ (Screen.toll r.sx F (ieval s (hval i + 1)) L.good - Screen.toll r.sx F (ieval s (hval i)) L.good) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) (@instHMul
     (Scale.R G) instMulZeroClassOfSemiring.toMul) (Scale.res G P) q) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq15 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have qq26 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (HFin n)) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F qq1 :); have qq5 := (Plot.app
        (@Screen.legal_toll G kx C X r.A A r.sx qq1) qq4 :); have qq7 := (plot_proof (fun (qq6 : NSA.Obj.El qq1.obj) => qqi1) :); have qq8 := (@Plot.app _ _ _ _ _ _ _ _ qq5 (fun (qq6 : NSA.Obj.El qq1.obj) => qqi1) qq7 :); have qq11 := (fun
        (qq9 : NSA.Obj.El qq1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (qq2 qq9)) 1 :); have qq12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty qq1 :); have qq14 := (fun
        (qq13 : NSA.Obj.El qq1.obj) => @hval._proof_1 n (qq2 qq13) :); have qq16 := (@legal_auto _ _ _ qq15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) qq1 :); have qq17 := (Transfer.Prog.plot_push _
        (fun ρ => Fin ρ.2) qq16 qq3 :); have qq18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (qq2 i)) qq12 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq14 qq17) :); have qq19 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) 1 qq1 :); have qq20 := (@Transfer.Prog.plot_read _ _ _ _ _ _ qq11 (Transfer.Prog.plot_push _ (fun ρ => ℕ) qq18 qq19) :); have qq21 := (Plot.app (@legal_ieval_const (fixed ℕ) (Arr r.A A) s qq1) qq20 :);
        have qq22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (IPred r.A)) L.good qq1 :); have qq23 := (Plot.app (@Scale.legal_sub G qq1) (Plot.app (Plot.app qq8 qq21) qq22) :); have qq24 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const
        (fixed ℕ) (Arr r.A A) s qq1) (fun i => hval (qq2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq14 qq17) :); (Plot.app qq23 (Plot.app (Plot.app qq8 qq24) qq22) :)
      have qq27 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        Screen.toll r.sx F (ieval s (hval i + 1)) L.good - Screen.toll r.sx F (ieval s (hval i)) L.good) qq26
      have qq28 := @Scale.small_hFinite _ _ this
      have qq29 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ this)
      have qq30 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq29
      have qq31 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
      have qq32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => Screen.toll r.sx F (ieval s (hval i + 1)) L.good - Screen.toll r.sx F
        (ieval s (hval i)) L.good) qq27
      have qq37 := fun (qq33 : Probe) (qq34 : NSA.Obj.El qq33.obj → NSA.Obj.El (HFin n)) (qq35 : Plot qq34) => @legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G P * q) qq33
      have qq38 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        Scale.res G P * q) qq37
      have qq39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => Scale.res G P * q) qq38
      have qq40 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have qq41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq30 qq31 _ qq40
      have qq42 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq32 qq39 True.intro qqq0)); intro i
  rw [sub_le_iff_le_add']
  apply (r.sx.toll_comp F (s (hval i)) _ f _).trans

  refine add_le_add le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show G.res (hcard A) ≤ G.res P by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 : (Hy ℝ) := hnatCast (hcard A)
                                        let qq3 := Scale.res G qq2
                                        let qq4 := Scale.res G P
                                        have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                        let qq8 := Scale.R.val qq3
                                        let qq9 := Scale.R.val qq4
                                        let qq10 := Tropic.Op.sub qq7 qq8 qq9
                                        let qq11 := P - qq9
                                        let qq12 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        have qq13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        let qq15 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq14
                                        have qq16 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq15
                                        have qq17 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq13 qq16
                                        have qq18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq2 P) (Tropic.X.NF.atom qq7 qq2) (Tropic.X.NF.atom qq7 P) qq17
                                        have qq19 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq2 P)) (Tropic.Op.leSub qq7 qq2 P) ac
                                        have qq20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq21 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        have qq22 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq20 qq13 qq21
                                        have qq23 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq10 _ _ _ qq18 qq19) qq22
                                        let qq25 := qq2 - qq8
                                        let qq27 := Tropic.Step.one qq7
                                        let qq29 := Tropic.Step.two qq7
                                        have qq30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have qq32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        have qq33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq32 rfl
                                        have qq34 := Tropic.X.NF.scale qq7 qq27 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ)
                                          (Tropic.X.NF.setup qq7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) 0 2 1 0 rfl (Tropic.Op.castRow qq7 2) (Tropic.X.NF.one qq7) qq33
                                        have qq37 := fun (qq28 : ¬Tropic.Cmp qq7 qq29 2 qq27) => have qq31 := (Tropic.X.D.small _ false _ false qq27 _ (Tropic.X.NF.one qq7) qq28 :); have qq35 := (Tropic.X.D.donePos _ _ _ _
                                          (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq31 qq33) qq34 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq35) :)
                                        have qq40 := fun (qq38 : Tropic.Good qq7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq38)
                                        have qq41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq37) qq40
                                        let qq45 : (Tropic.Basis qq7) := { base := 7, env := Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq11) (Tropic.fork qq7 1 (fun h => qq27) fun h => qq10)) (Tropic.fork qq7 3 (fun h => qq25)
                                          (Tropic.fork qq7 4 (fun h => qq2) fun h => qq8)) }
                                        let qq50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        let qq51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq50
                                        have qq53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        let qq57 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
                                        have qq58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq51
                                        let qq60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq57
                                        let qq61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq57
                                        have qq62 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq51 qq61 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq51 qq58 qq59
                                        have qq63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq8 qq9) (Tropic.X.NF.atom qq7 qq8) (Tropic.X.NF.atom qq7 qq9) qq62
                                        have qq65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq60
                                        let qq67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq50
                                        have qq68 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq51 qq67 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq60 qq65 qq66
                                        let qq70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq12
                                        have qq71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq70
                                        have qq72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq58 qq71
                                        let qq73 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq60 qq70
                                        have qq74 := Tropic.X.NF.sub qq7 P qq9 qq11 qq70 qq61 qq73 (Tropic.Op.subRow qq7 P qq9) (Tropic.X.NF.atom qq7 P) (Tropic.X.NF.atom qq7 qq9) qq72
                                        have qq75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq76 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq58 qq75 qq21
                                        let qq77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq12
                                        have qq79 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good qq7 _ qq2 _ _ _ qq18 qq19) qq22
                                        let qq80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq14
                                        have qq81 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq80 qq61
                                        let qq82 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq80
                                        have qq83 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq82
                                        have qq84 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq81 qq75 qq83
                                        have qq85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq80
                                        have qq86 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq80 qq60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq80 qq58 qq85
                                        have qq88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq94 := Tropic.Op.impApp _ _ (@Scale.res_approx G P) (OK.modG v)
                                        have qq95 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq27 qq11) (@Iff.refl _) qq94
                                        have qq106 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.val G qq3) (XRTrop.val G qq4) (Tropic.Op.subRow qq7 qq8 qq9)
                                        have qq107 := Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl
                                        have qq108 := Tropic.spot_intro qq7 qq45 2 qq10 7 rfl rfl
                                        have qq110 := Tropic.Mag.rootMark qq7 (Scale.v G)
                                        have qq115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq65 qq16
                                        let qq116 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq15 qq67
                                        have qq117 := Tropic.X.NF.sub qq7 qq2 qq8 qq25 qq15 qq51 qq116 (Tropic.Op.subRow qq7 qq2 qq8) (Tropic.X.NF.atom qq7 qq2) (Tropic.X.NF.atom qq7 qq8) qq115
                                        have qq120 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq15 qq61
                                        have qq121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77
                                        let qq122 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq15
                                        let qq123 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77
                                        have qq124 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq122 qq123
                                        have qq125 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq120 qq121 qq124
                                        have qq126 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq61
                                        have qq127 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq15 qq80 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq61 qq88 qq126
                                        have qq128 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq67
                                        have qq129 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq67 qq77 qq70 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq67 qq75 qq128
                                        have qq130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq67
                                        let qq131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq67
                                        have qq132 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq80 qq70 qq122 qq123 qq61 qq67 qq131 qq127 qq129 qq130
                                        have qq134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq135 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq134 qq65 qq21
                                        have qq141 := Tropic.checked qq7 qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 2)))))) 7 rfl rfl
                                        have qq143 := fun (qq1 : ¬qq3 ≤ qq4) => have qq56 := (fun (qq54 : ¬Tropic.Good qq7 true false qq10) => qq1 (@Iff.mpr _ _ (@RTrop.le G qq3 qq4) (@Iff.mpr _ _ (Tropic.Op.leSub qq7 qq8 qq9)
                                          (@Tropic.Step.sign_cover qq7 qq10 qq54))) :); have qq64 := (Tropic.X.D.good _ _ qq2 _ _ _ qq63 (Classical.byContradiction qq56) :); have qq99 := (fun (qq26 : ¬Tropic.Cmp qq7 (Scale.v G) qq2 qq27) =>
                                          have qq49 := (fun (qq43 : Tropic.Promo qq7 true qq2 qq8) => have qq44 := (Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq43) (Tropic.Step.cmp_z _ _ _ _ qq26) :);
                                          have qq46 := (Tropic.Mag.weak qq7 qq45 (Scale.v G) (Scale.v G) qq8 (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro qq7 qq45 5 qq8 7 rfl rfl) qq27 (Tropic.Pack.spot (Nat.pow 7 1))
                                          (Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G qq3) rfl) qq44 (Tropic.Mag.rootMark qq7 (Scale.v G)) :); have qq47 := (Tropic.Mag.weak _ _ _ qq29 _ _
                                          (Tropic.spot_intro qq7 qq45 4 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq45 5 qq8 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq43) (Tropic.Step.cmp_z _ _ _ _ qq26) (Tropic.Mag.twoMark qq7
                                          (Scale.v G)) :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq27 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 4 qq2 7 rfl rfl) qq26 qq41 _
                                          (Tropic.Mag.plus _ _ _ _ qq46 _ qq47) (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq48 :) :); have qq52 := (Tropic.X.D.lack qq7 qq2 true qq8 qq51
                                          (Tropic.X.NF.atom qq7 qq8) qq49 :); have qq69 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq52 qq53) qq64 qq68 :); have qq91 := (fun (qq42 : ¬Tropic.Promo qq7 true qq2 qq11) =>
                                          have qq78 := (Tropic.X.D.negate qq7 true qq2 qq73 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq77) (Tropic.X.D.lack qq7 qq2 true qq11 qq73 qq74 qq42) qq76 :);
                                          have qq87 := (Tropic.X.D.plus qq7 true qq2 qq60 qq82 qq80 qq69 (Tropic.X.D.plus _ _ _ _ _ _ qq79 qq78 qq84) qq86 :); have qq89 := (Tropic.X.D.doneNeg _ _ _ _ _ qq87
                                          (Tropic.X.NF.atom qq7 qq2) qq88 :); have qq90 := (Tropic.Step.sign_zero qq7 qq2 (Cash.NSARules.nat_nonneg (hcard A)) qq89 :); (Tropic.Step.cmp_z _ _ _ _ qq26 qq90 :) :);
                                          have qq92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq91) :); have qq93 := (Tropic.Step.cmp_link _ qq29 _ _ qq92 (Tropic.Step.cmp_z _ _ _ _ qq26) :);
                                          have qq96 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq45 1 qq27 7 rfl rfl) qq95 qq93 :);
                                          have qq97 := (Tropic.Mag.weak _ _ _ qq29 _ _ (Tropic.spot_intro qq7 qq45 4 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) qq92 (Tropic.Step.cmp_z _ _ _ _ qq26)
                                          (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 1 qq27 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 4 qq2 7 rfl rfl) qq26 qq41 _
                                          (Tropic.Mag.plus _ _ _ _ qq96 _ qq97) (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq98 :) :); have qq100 := (Tropic.Op.impApp _ _ (@Scale.res_approx G qq2)
                                          (Classical.byContradiction qq99) :); have qq101 := (@Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq27 qq25) (@Iff.refl _) qq100 :); have qq104 := (fun (qq102 : Tropic.Good qq7 false false qq10) =>
                                          have qq103 := (@Iff.mpr _ (Tropic.Good qq7 true true qq10) (Tropic.Op.leSub qq7 qq8 qq9) (Tropic.Step.of_zero _ _ true qq102) :); (qq1 (Iff.mpr (@RTrop.le G qq3 qq4) qq103) :) :);
                                          have qq109 := (Tropic.X.G.lower _ _ _ qq106 rfl qq104 :); have qq111 := (Tropic.Mag.weak qq7 qq45 (Scale.v G) (Scale.v G) qq27 (Tropic.Pack.spot (Nat.pow 7 1)) qq107 qq10 (Tropic.Pack.spot
                                          (Nat.pow 7 2)) qq108 qq109 qq41 qq110 :); have qq114 := (fun (qq24 : Tropic.Promo qq7 false qq10 qq25) => have qq105 := (Tropic.Step.cmp_link _ qq29 _ _
                                          (Tropic.Step.promo_cmp _ _ _ _ qq24) qq104 :); have qq112 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq108 _ _ (Tropic.spot_intro qq7 qq45 3 qq25 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq24) qq104
                                          (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 3 qq25 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 1 _ 7 rfl rfl) qq101 qq105 _
                                          (Tropic.Mag.plus _ _ _ _ qq111 _ qq112) (@Tropic.checked qq7 qq45 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq113 :) :); have qq118 := (Tropic.X.D.lack qq7 qq10 false qq25 qq116 qq117 qq114 :);
                                          have qq138 := (fun (qq5 : ¬Tropic.Promo qq7 true qq10 qq11) => have qq119 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq74 qq5) qq76 :);
                                          have qq133 := (Tropic.X.D.plus _ _ _ _ _ _ qq23 (Tropic.X.D.plus _ _ _ _ _ _ qq118 qq119 qq125) qq132 :); have qq136 := (Tropic.X.D.doneNeg qq7 true qq10 qq131 (@Cash.Proof.node (Hy ℝ)
                                          (Tropic.X.NF.setup qq7) qq60 qq51) qq133 qq63 qq135 :); have qq137 := (@Iff.mpr _ (Tropic.Good qq7 true true qq10) (Tropic.Op.leSub qq7 qq8 qq9) qq136 :); (qq1 (Iff.mpr
                                          (@RTrop.le G qq3 qq4) qq137) :) :); have qq139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq138) :); have qq140 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq108 _ _
                                          (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) qq139 qq104 (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq142 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro qq7 qq45 0 qq11 7 rfl rfl) _ _ qq107 qq95 (Tropic.Step.cmp_link _ qq29 _ _ qq139 qq104) _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq140) qq141 :); (Tropic.Mag.finish _ _ qq142 :)
                                        exact Classical.byContradiction qq143)) qn)
  rw [←Scale.sum_const]
  (suffices qqq0 : ∀ (i_1 : NSA.Obj.El A), Screen.toll r.sx F (ieval s (hval i + 1)) (cap L.good (fiber (ieval s (hval i)) i_1)) ≤ q from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1
      have qq13 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
      have qq18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))))
      have qq23 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El A) (qq3 : Plot qq2) => have qq4 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F qq1 :); have qq5 := (Plot.app
        (@Screen.legal_toll G kx C X r.A A r.sx qq1) qq4 :); have qq7 := (plot_proof (fun (qq6 : NSA.Obj.El qq1.obj) => qqi1) :); have qq8 := (@Plot.app _ _ _ _ _ _ _ _ qq5 (fun (qq6 : NSA.Obj.El qq1.obj) => qqi1) qq7 :);
        have qq9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr r.A A)) (ieval s (hval i + 1)) qq1 :); have qq12 := (fun (qq10 : NSA.Obj.El qq1.obj) => @cap._proof_1 r.A L.good (fiber (ieval s (hval i)) (qq2 qq10)) :);
        have qq14 := (@legal_auto _ _ _ qq13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred r.A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty r.A) L.good) qq1 :);
        have qq17 := (fun (qq15 : NSA.Obj.El qq1.obj) => @fiber._proof_1 r.A A (ieval s (hval i)) (qq2 qq15) :); have qq19 := (@legal_auto _ _ _ qq18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr r.A A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty r.A) A) (ieval s (hval i))) qq1 :);
        have qq20 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) qq19 qq3 :); have qq21 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i_1 => fiber (ieval s (hval i)) (qq2 i_1)) qq14
        (@Transfer.Prog.plot_read _ _ _ _ _ _ qq17 qq20) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app qq8 qq9) (fun i_1 => cap L.good (fiber (ieval s (hval i)) (qq2 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq12 qq21) :)
      have qq24 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Screen.toll r.sx F
        (ieval s (hval i + 1)) (cap L.good (fiber (ieval s (hval i)) i_1))) qq23
      have qq25 := @Scale.small_hFinite _ _ qqi1
      have qq26 := @testable_sub _ (HFinset.pred (HFinset.univ A)) (@Scale.Small.testable _ _ qqi1)
      have qq27 := @Scale.instSlimSupportCountOfTestableISubPred _ _ qq26
      have qq28 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qqi1)
      have qq29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ A))) (fun i_1 => Screen.toll r.sx F (ieval s (hval i + 1)) (cap L.good (fiber (ieval s
        (hval i)) i_1))) qq24
      have qq33 := fun (qq30 : Probe) (qq31 : NSA.Obj.El qq30.obj → NSA.Obj.El A) (qq32 : Plot qq31) => @legal_auto _ _ _ (Scale.instAllLegalR G) q qq30
      have qq34 := @legal_fun (NSA.Obj.El A) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn A) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => q) qq33
      have qq35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El A) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ A))) (fun i => q) qq34
      have qq36 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq27 qq28 _ (@instSupportCount A (HFinset.univ A))
      have qq37 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ qq29 qq35 True.intro qqq0)); intro j
  obtain ⟨k,hk⟩ := step (hval i) (by (suffices qqq0 : ∀ (n : ℕ) (i : Fin n), i.val < n from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have qq21 := fun (qq1 : ShelfModel.Stage) => have qq19 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : NSA.Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                           (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq18 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2
                                           (qq6.run i))) (qq8 : NSA.Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage)
                                           (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ qq10 :);
                                           have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq7 i).val) (@Transfer.Prog.models_empty qq6.stage) qq11 :); have qq13 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) qq12 (Rep.reidx qq3 qq6) :); have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq13 :); have qq16 := (fun
                                           (qq15 : ShelfModel.Sample) => qqq0 (qq2 (qq6.run qq15)) (qq7 qq15) :); (Transfer.doneBase qq6.stage _ (Transfer.finish _ _ qq14 qq16) :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq18 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq19 :)
                                         exact Transfer.doneClose _ _ qq21); clear n nc step last this t i; intro n i); exact i.isLt) j
  apply (next_pay v L f _ _ k ?_).trans (bound k)
  simp only [mem_cap,mem_fiber]
  exact fun a ha b hb => hk _ ha.1 _ hb.1 ha.2 hb.2

variable [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D]

/-- Pay for retained mass by fill (Laser); control mean mass on
complement within good by fractional overlap; charge splitting to fees. -/
theorem laser_fee (v : OK c P) (L : r.Laser P p h) (f : F.Within 0 1) :
    G.res p * F.tr - ravg (fun d => fill (r.bare d) F) ≤
      h + (G.res P ^ 2 * G.res (hcard I)) * ravg (fun i => r.fee (seedRay c P i) F) := by
  rw [mul_assoc,←sum_eq_mul_ravg (h := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Rig.legal_fee r J) (Plot.app (legal_ieval_const (seedRay c P) J) a)) (legal_auto F J)) _]
  let q := Scale.sum (fun i => r.fee (seedRay c P i) F)
  have qn : 0 ≤ q := Scale.sum_nonneg (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Rig.legal_fee r J) (Plot.app (legal_ieval_const (seedRay c P) J) a)) (legal_auto F J)) (fun i => r.fee_nonneg _ _)
  let z := r.sx.mass F L.good
  let k := X.dim - (r.sx.atSet L.good).dim
  let a d := r.sx.mass F (L.good ∩ₚ ¬ₚ(L.θ d))
  have e : z ≤ ravg (fun d => fill (r.bare d) F) + (h-k) + ravg a + G.res P^2 * q := by
    (suffices qqq0 : ∀ (i : NSA.Obj.El D), z ≤ fill (Rig.bare r i) F + (h - k) + a i + Scale.res G P ^ 2 * q from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 _ qqi2 _ qqi3
        let qq1 := HDist.measure (HDist.unif D)
        have qq2 := @HMeasure.slim_of_testable _ qq1 (@Scale.Small.testable _ _ qqi1)
        have qq3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq2) z rfl
        have qq12 := fun (qq4 : Probe) (qq5 : NSA.Obj.El qq4.obj → NSA.Obj.El D) (qq6 : Plot qq5) => have qq7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X qq4 :); have qq8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z qq4 :);
          have qq9 := (Plot.app (Plot.app (@legal_fill G kx C qq4) qq7) qq8 :); have qq10 := (Plot.app (@legal_bare G kx C c I D X Z r qq4) qq6 :); have qq11 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F qq4 :);
          (Plot.app (Plot.app qq9 qq10) qq11 :)
        have qq13 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => fill
          (Rig.bare r i) F) qq12
        have qq14 := @instModMassMeasure D G (HDist.unif D)
        have qq15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval qq1) (fun i => fill (Rig.bare r i) F) qq13
        have qq16 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq2) (h - k) rfl
        have qq25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
        have qq29 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
        have qq35 := fun (qq17 : Probe) (qq18 : NSA.Obj.El qq17.obj → NSA.Obj.El D) (qq19 : Plot qq18) => have qq20 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F qq17 :); have qq21 := (Plot.app
          (@Screen.legal_mass G kx C X r.A r.sx qq17) qq20 :); have qq24 := (fun (qq22 : NSA.Obj.El qq17.obj) => @cap._proof_1 r.A L.good (inv (ieval L.θ (qq18 qq22))) :); have qq26 := (@legal_auto _ _ _ qq25 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred r.A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty r.A) L.good) qq17 :); have qq28 := (fun (qq27 : NSA.Obj.El qq17.obj) =>
          @inv._proof_1 r.A (ieval L.θ (qq18 qq27)) :); have qq30 := (@legal_auto _ _ _ qq29 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty r.A) qq17 :); have qq31 := (Plot.app
          (@legal_ieval_const D (IPred r.A) L.θ qq17) qq19 :); have qq32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → Prop) qq30 qq31 :); have qq33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → Prop) _ _ (fun i => inv (ieval L.θ
          (qq18 i))) qq26 (@Transfer.Prog.plot_read _ _ _ _ _ _ qq28 qq32) :); (@Plot.app _ _ _ _ _ _ _ _ qq21 (fun i => cap L.good (inv (ieval L.θ (qq18 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ qq24 qq33) :)
        have qq36 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => a i) qq35
        have qq37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval qq1) (fun i => a i) qq36
        have qq38 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ qq2) (Scale.res G P ^ 2 * q) rfl
        have qq39 := Sums.add _ (Sums.add _ (Sums.add _ qq15 qq16) qq37) qq38
        have qq40 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq2 qq14 _ (@instSupportSupp D qq1)
        have qq41 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq3 qq39 True.intro qqq0)); intro d
    apply (reads_pay v L f d q qn (fun i => Scale.single_le_sum (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Rig.legal_fee r J) (Plot.app (legal_ieval_const (seedRay c P) J) a)) (legal_auto F J))
      (fun _ => r.fee_nonneg _ _) i)).trans
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    apply (r.sx.mass_mono f (q:=L.θ d) (by simp)).trans
    apply (pay_marker (r.bare d) _ f).trans
    unfold k; linarith only [L.loss d]

  have b : ravg a ≤ (1-G.res p) * z :=
    r.sx.blackouts f L.θ L.good p L.nonneg L.le_one L.coverage
  have t : G.res p * (F.tr-z) ≤ k := by
    have n : 0 ≤ F.tr-z := by rw [←moment_top]; exact sub_nonneg.mpr (moment_mono f le_top)
    apply (mul_le_of_le_one_left n (show G.res p ≤ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                         have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                                         let qq4 := Tropic.Step.one qq3
                                                         let qq5 := Scale.R.val (Scale.res G p)
                                                         let qq6 := Tropic.Op.sub qq3 qq5 qq4
                                                         let qq7 := Tropic.Op.sub qq3 p qq4
                                                         let qq8 := p - qq5
                                                         let qq9 : (Tropic.Basis qq3) := { base := 13, env := Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq6) (Tropic.fork qq3 1 (fun h => qq4) fun h => qq5)) (Tropic.fork qq3 3 (fun h =>
                                                           qq7) (Tropic.fork qq3 4 (fun h => p) fun h => qq8)) }
                                                         have qq10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq9 3 qq7 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl)
                                                           (Tropic.Op.subRow qq3 p qq4)
                                                         have qq11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl)
                                                           (Tropic.Op.subRow qq3 p qq5)
                                                         have qq12 := Tropic.Lin.rzPlus _ _ _ qq10 _ (Tropic.Lin.rzNeg _ _ _ qq11)
                                                         have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl)
                                                           (Tropic.Op.subRow qq3 qq5 qq4)
                                                         have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ qq12
                                                         have qq15 := @Iff.mp (p ≤ 1) (Tropic.Good qq3 true true qq7) (Tropic.Op.leSub qq3 p qq4) (@Rig.Laser.le_one G kx C c X Z I D r P p h L)
                                                         have qq16 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq3 qq9 3 qq7 13 rfl rfl) qq15
                                                         have qq23 := fun (qq21 : Tropic.Good qq3 false false qq4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq21)
                                                         let qq35 := Tropic.Step.two qq3
                                                         have qq62 := fun (qq60 : ¬Tropic.Good qq3 true false qq4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ qq60)
                                                         have qq63 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) (Classical.byContradiction qq62)
                                                         have qq81 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) qq5 (@Scale.R.val G 1)))
                                                         have qq115 := fun (qq1 : ¬Scale.res G p ≤ 1) => have qq28 := (fun (qq26 : ¬Tropic.Good qq3 true false qq6) => have qq27 := (Iff.mpr (@RTrop.le G (Scale.res G p) 1) (@Iff.mpr _ _
                                                           (@Tropic.Op.leSub qq3 qq5 qq4) (@Tropic.Step.sign_cover qq3 qq6 qq26)) :); (qq1 qq27 :) :); have qq29 := (Tropic.Lin.ofGood _ _ _ qq4 _ _ _
                                                           (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) (Classical.byContradiction qq28) :); have qq33 := (fun (qq24 : ¬Tropic.Promo qq3 true qq4 qq5) =>
                                                           have qq25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl) qq24 :); have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 2))) qq25 (Tropic.Pack.spot (Nat.pow 13 0)) qq29 :); have qq31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq9 _ qq4 _
                                                           (Tropic.Lin.rzNeg _ _ _ qq13)) _ qq30 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) _ qq31 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl)
                                                           (Tropic.Step.pos_one qq3) :) :); have qq34 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq33) :); have qq36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) (@Scale.R.mod G (Scale.res G p)) (Tropic.Step.cmp_link _ qq35 _ _ qq34 qq23)
                                                           (Tropic.Mag.rootMark qq3 (Scale.v G)) :); have qq47 := (fun (qq45 : Tropic.Good qq3 true true qq6) => have qq46 := (Iff.mpr (@RTrop.le G (Scale.res G p) 1) (@Iff.mpr _ _
                                                           (@Tropic.Op.leSub qq3 qq5 qq4) qq45) :); (qq1 qq46 :) :); have qq49 := (fun (qq44 : ¬Tropic.Promo qq3 false qq6 qq8) => Tropic.Lin.finish qq3 qq9 true qq6 true (Tropic.Pack.spot
                                                           (Nat.pow 13 0)) (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                                                           (Tropic.Pack.spot (Nat.pow 13 5)))) (@Tropic.Lin.plus qq3 qq9 _ qq6 _ (Tropic.Lin.ofZero _ _ true qq6 _ qq14) _ (@Tropic.Lin.plus qq3 qq9 _ qq6 _ qq16 _
                                                           (@Tropic.Lin.ofNotPromo qq3 qq9 qq6 _ qq8 _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) qq44))) 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) qq47 :);
                                                           have qq50 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq49) :); have qq51 := (Tropic.Lin.ofGood _ _ true p true _ _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl)
                                                           (Tropic.Step.sign_cover _ _ qq50) :); have qq68 := (fun (qq59 : ¬Tropic.Cmp qq3 qq35 qq6 qq5) => have qq64 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl) qq59 :); have qq65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) qq63 (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 2))) qq64 :); have qq66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq9 _ qq6 _ (Tropic.Lin.rzNeg _ _ _ qq13)) _ qq65 :);
                                                           (Tropic.Lin.finish qq3 qq9 true qq6 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) qq66 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) qq47 :) :); have qq72 := (fun
                                                           (qq69 : Tropic.Good qq3 false false qq6) => have qq70 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ qq5 (@Scale.R.val G 1)) (Tropic.Good qq3 true true qq6)
                                                           (Tropic.Op.leSub qq3 qq5 qq4) (Tropic.Step.of_zero _ _ true qq69) :); (qq1 (Iff.mpr (@RTrop.le G (Scale.res G p) 1) qq70) :) :); have qq73 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 2 qq5 13 rfl rfl) (Classical.byContradiction qq68) qq72 (Tropic.Mag.twoMark qq3 (Scale.v G)) :);
                                                           have qq79 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq49) :); have qq86 := (fun (qq82 : @Eq (NSA.Obj.El (fixed ℝ)) qq5 (@Scale.R.val G 1)) =>
                                                           have qq83 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq3 qq5 qq4) qq82) :); have qq84 := (@Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ qq5 (@Scale.R.val G 1))
                                                           (Tropic.Good qq3 true true qq6) (Tropic.Op.leSub qq3 qq5 qq4) qq83 :); (qq1 (Iff.mpr (@RTrop.le G (Scale.res G p) 1) qq84) :) :); have qq87 := (Tropic.Op.impApp _ _ (@Scale.R.gap G
                                                           (Scale.res G p) 1) (Iff.mpr qq81 qq86) :); have qq89 := (fun (qq80 : ¬Tropic.Cmp qq3 (Scale.v G) qq4 qq6) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1
                                                           (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq5 (@Scale.R.val G 1))))) (@Iff.refl _) qq87 (@Iff.mpr _ _ (@Iff.refl _) qq80) :);
                                                           have qq90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) (Classical.byContradiction qq89) qq23
                                                           (Tropic.Mag.rootMark qq3 (Scale.v G)) :); have qq91 := (Tropic.Mag.weak _ _ _ qq35 _ _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) _ _
                                                           (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) qq79 qq72 (Tropic.Mag.twoMark qq3 (Scale.v G)) :); have qq93 := (fun (qq19 : ¬Tropic.Good qq3 false false p) => have qq55 := (fun
                                                           (qq53 : Tropic.Good qq3 true true p) => have qq54 := (Tropic.Step.sign_zero qq3 p (@Rig.Laser.nonneg G kx C c X Z I D r P p h L) qq53 :); (qq19 qq54 :) :); have qq76 := (fun
                                                           (qq20 : ¬Tropic.Cmp qq3 (Scale.v G) p qq4) => have qq40 := (fun (qq38 : Tropic.Cmp qq3 qq35 p qq4) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq3 qq9 _ _ qq4 _
                                                           (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) p _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) qq20 qq23 _ (@Tropic.Mag.weak qq3 qq9 _ qq35 p _
                                                           (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) qq4 _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) qq38 qq19 (@Tropic.Mag.twoMark qq3 _)) (@Tropic.checked qq3 qq9 _ 13 rfl rfl)) :);
                                                           have qq41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) qq40 :); have qq42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq9 _ p _
                                                           (@Tropic.Lin.rzPlus qq3 qq9 _ qq13 _ qq11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) qq41 :); have qq57 := (fun (qq37 : ¬Tropic.Cmp qq3 qq35 p qq6) =>
                                                           have qq43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) qq37 :); have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 0))) qq43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq51 :); (Tropic.Lin.finish qq3 qq9 true p true (Tropic.Pack.spot (Nat.pow 13 4))
                                                           (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                           (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                           (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ qq42 _ qq52) 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) qq55 :) :);
                                                           have qq58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) (Classical.byContradiction qq57) qq19
                                                           (Tropic.Mag.twoMark qq3 (Scale.v G)) :); have qq74 := (Tropic.Mag.plus _ _ _ _ qq36 _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq73) :); have qq75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) qq20 qq23 _ qq74 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ qq75 :) :); have qq77 := (Tropic.Op.impApp _ _ (@Scale.res_approx G p) (Classical.byContradiction qq76) :); have qq78 := (@Iff.mp _ (¬Tropic.Cmp qq3
                                                           (Scale.v G) qq4 qq8) (@Iff.refl _) qq77 :); have qq92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) _ _
                                                           (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) qq78 (Tropic.Step.cmp_link _ qq35 _ _ qq79 qq72) _ (Tropic.Mag.plus _ _ _ _ qq90 _ qq91) (@Tropic.checked qq3 qq9 _ 13 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ qq92 :) :); have qq95 := (fun (qq18 : ¬Tropic.Cmp qq3 (Scale.v G) p qq4) => Tropic.Step.cmp_z _ _ _ _ qq18 (Classical.byContradiction qq93) :);
                                                           have qq96 := (Tropic.Op.impApp _ _ (@Scale.res_approx G p) (Classical.byContradiction qq95) :); have qq97 := (@Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v G) qq4 qq8) (@Iff.refl _) qq96 :);
                                                           have qq101 := (fun (qq99 : Tropic.Cmp qq3 qq35 qq4 p) => Tropic.Step.cmp_link _ _ _ _ qq99 qq23 (Classical.byContradiction qq93) :);
                                                           have qq102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq3 qq9 4 p 13 rfl rfl) qq101 :); have qq105 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero qq3 qq9 _ qq4 _ (@Tropic.Lin.rzPlus qq3 qq9 _ (Tropic.Lin.rzNeg _ _ _ qq13) _ (Tropic.Lin.rzNeg _ _ _ qq11))) (Tropic.Pack.spot (Nat.pow 13 0)) qq29 :);
                                                           have qq107 := (fun (qq98 : ¬Tropic.Promo qq3 false qq4 qq8) => have qq103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) qq98 :);
                                                           have qq104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) qq102 (Tropic.Pack.spot (Nat.pow 13 5)) qq103 :);
                                                           (Tropic.Lin.finish qq3 qq9 true qq4 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))
                                                           (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 5))))
                                                           (Tropic.Lin.plus _ _ _ _ _ qq105 _ qq104) 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) (Tropic.Step.pos_one qq3) :) :); have qq108 := (Tropic.Step.promo_cmp _ _ _ _
                                                           (Classical.byContradiction qq107) :); have qq110 := (fun (qq17 : Tropic.Promo qq3 false qq6 qq8) => have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq9 1 qq4 13 rfl rfl) qq97 (Tropic.Step.cmp_link _ qq35 _ _ qq108 qq23) _
                                                           (@Tropic.Mag.plus qq3 qq9 _ _ qq90 _ (@Tropic.Mag.weak qq3 qq9 _ qq35 qq6 _ (Tropic.spot_intro qq3 qq9 0 qq6 13 rfl rfl) qq8 _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl)
                                                           (@Tropic.Step.promo_cmp qq3 qq6 qq8 _ qq17) qq72 (Tropic.Mag.twoMark qq3 (Scale.v G)))) (@Tropic.checked qq3 qq9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :) :);
                                                           have qq111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq3 qq9 5 qq8 13 rfl rfl) qq110 :); have qq112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 3))) qq16 (Tropic.Pack.spot (Nat.pow 13 5)) qq111 :); have qq113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq14) _ qq112 :);
                                                           (Tropic.Lin.finish qq3 qq9 true qq6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 5)))) qq113 0 (@Tropic.checked qq3 qq9 _ 13 rfl rfl) qq47 :)
                                                         exact Classical.byContradiction qq115))).trans
    simpa [k,z,Screen.mass] using moment_slope f (le_top (a:=r.sx.atSet L.good))
  change _ ≤ h + G.res P^2 * q
  linarith only [e,t,b]

def headFactor (I : NSA.Obj.{0}) (P : ℝˢ) (ε : G.R) :=
  (G.res P ^ 2 * G.res (hcard I) *
    (G.res (initial P)^2 * G.res P + G.res P + 2))^2 / ε

omit [G.Small I] [HFinite I] [Nonempty I] in
set_option maxHeartbeats 4000000 in
theorem headFactor_props (v : OK c P) (sz : (hcard I : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    {ε : G.R} (pe : 0 < ε) (lo : 1 ≼ₐ[c.d] ε) :
    0 ≤ headFactor I P ε ∧ headFactor I P ε ≼ₐ[c.d] 1 := by
  unfold headFactor
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard I)
   let q3 := Scale.res G q2
   let q4 := Scale.res G P ^ 2 * q3
   let q5 := Scale.res G (initial P) ^ 2 * Scale.res G P
   let q6 := q5 + Scale.res G P
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := q6 + 2
   let q9 := q4 * q8
   let q10 := q9 ^ 2
   let q11 := q10 / ε
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q15 : (Hy ℝ) := hnatCast (Clock.q c)
   let q16 := Scale.R.val (Scale.res G q15)
   let q17 := Scale.R.val q10 / Scale.R.val ε
   let q18 := Tropic.Step.one q14
   let q20 := Tropic.Op.inv q14 (Scale.R.val ε)
   have q21 := Tropic.Op.ltNot q14 (Tropic.Step.zero q14) (Scale.R.val ε)
   have q23 := fun (q19 : ¬Tropic.Good q14 true false q20) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val ε)) (¬Tropic.Good q14 true true (Scale.R.val ε)) q21 (Iff.mp (@RTrop.lt G 0 ε) pe) (@Iff.mp _ _
     (@Tropic.Step.inv_good q14 _ q20 rfl _ _) (@Tropic.Step.sign_cover q14 q20 q19))
   let q24 := Scale.R.val q9 ^ 2
   have q25 := Tropic.Step.prod_sign _ q24 _ q17 (@Tropic.Op.divRow q14 _ _) false _ (@Tropic.Step.square q14 _ _ (@Tropic.Op.powTwo q14 _)) (Classical.byContradiction q23)
   have q26 := @Iff.mpr _ (Tropic.Good q14 true false q17) (@RTrop.le G 0 q11) q25
   let q30 := Tropic.Step.two q14
   have q32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q32 rfl
   have q34 := Tropic.X.NF.scale q14 q18 10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14))) 0 10 9 0 rfl (Tropic.Op.castRow q14 10) (Tropic.X.NF.one q14) q33
   have q37 := fun (q29 : ¬Tropic.Cmp q14 q30 10 q18) => have q31 := (Tropic.X.D.small _ false _ false q18 _ (Tropic.X.NF.one q14) q29 :); have q35 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q31 q33) q34 :);
     (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q14 10) (Tropic.Step.of_zero _ _ true q35) :)
   have q40 := fun (q38 : Tropic.Good q14 false false 10) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q14 10) (Tropic.Step.of_zero _ _ true q38)
   have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q40
   let q42 := Scale.R.val (Scale.res G (initial P))
   let q43 := initial P - q42
   let q44 := Scale.R.val (Scale.res G P)
   let q45 := q44 ^ 2
   let q46 := Scale.R.val q3
   let q47 := Scale.R.val (Scale.res G P ^ 2) * q46
   let q48 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val G 2)
   let q49 := Scale.R.val q4 * Scale.R.val q8
   let q50 := P ^ 2
   let q51 := 10 * q50
   let q52 := q15 - q16
   let q53 := Scale.R.val q5 + q44
   let q54 := q42 ^ 2
   let q55 := Scale.R.val (Scale.res G (initial P) ^ 2) * q44
   let q56 := P - q44
   let q57 := Tropic.Op.mul q14 q44 q56
   let q58 := Tropic.Op.mul q14 q56 q56
   let q59 := q2 - q46
   have q60 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                          (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                          Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 0 q18 149 rfl rfl
   have q61 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                          (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                          Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 1 q17 149 rfl rfl
   have q62 := Tropic.X.G.upper q14 (XRTrop.residue G) q17 (XRTrop.val G q11) (@Eq.refl Bool true)
   let q63 := Tropic.Mag.join q14 q16 (Scale.v G)
   have q64 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q63)
   have q66 := Tropic.checked q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                       (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                       Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 149 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 149 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 149 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 149 1))))) 149 rfl rfl
   let q70 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q16 q15) (Scale.v G)
   have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q70)
   have q74 := @Iff.mp _ (¬Tropic.Cmp q14 q15 (Scale.v G) q18) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
   have q75 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                          (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                          Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 14 (Scale.v G) 149 rfl rfl
   have q76 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                          (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                          Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 15 (Tropic.Step.cost q14 (Scale.v G)) 149 rfl rfl
   have q77 := Tropic.Mag.weak _ _ _ q30 _ _ q75 _ _ q76 (Tropic.Step.cost_lb q14 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q14 q70)
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ q70 _ _ (@Tropic.spot_intro q14 _ 15 _ 149 rfl rfl) q71) _ q77
   have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q78
   have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 14 _ 149 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))) q41 _ q79 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true))
   have q85 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) P _ _ _ 1 1 q32
   have q86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q87 := Tropic.X.NF.mul _ P P q50 _ _ _ (Tropic.Op.powTwo q14 P) (Tropic.X.NF.atom q14 P) (Tropic.X.NF.atom q14 P) q86
   have q88 := Tropic.Step.square q14 P q50 (Tropic.Op.powTwo q14 P)
   let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q89
   have q91 := Tropic.X.D.good q14 true q51 false q50 q90 q87 q88
   have q92 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q89
   have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q92 rfl
   have q94 := Tropic.Op.scaleMul q14 10 q50 q51 1 10 rfl (Tropic.Op.castRow q14 10)
   have q95 := Tropic.X.NF.scale q14 q50 q51 q90 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q89) 0 10 9 0 rfl q94 q87 q93
   have q96 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q91 q93) q95
   have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) q92 rfl
   have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q89 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q111 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 12 P 149 rfl rfl
   have q112 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 13 q50 149 rfl rfl
   have q126 := Tropic.Step.square q14 q44 q45 (Tropic.Op.powTwo q14 q44)
   have q143 := @Iff.mp _ (¬Tropic.Cmp q14 q30 q15 q18) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q144 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 19 q15 149 rfl rfl
   have q145 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 16 (Tropic.Step.cost q14 q15) 149 rfl rfl
   have q146 := Tropic.Mag.weak _ _ _ q30 _ _ q144 _ _ q145 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q143) (Tropic.Mag.twoMark q14 q70)
   have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ q70 q15 _ (@Tropic.spot_intro q14 _ 16 _ 149 rfl rfl) (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) _ q146
   have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q147
   have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q159 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q160 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q158 q159
   have q161 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q15 q16) (Tropic.X.NF.atom q14 q15) (Tropic.X.NF.atom q14 q16) q160
   have q163 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14))
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q163 q158 q164
   have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q169 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q158 q168
   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 18 q16 149 rfl rfl
   have q178 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 17 (Tropic.Step.cost q14 q16) 149 rfl rfl
   let q179 := Tropic.Mag.join q14 q30 q16
   have q180 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q179)
   have q189 := fun (q183 : Tropic.Cmp q14 q30 (Tropic.Step.cost q14 q15) q18) => have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q30 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) _
     (@Tropic.Mag.weak q14 _ q30 q30 _ _ q145 q18 _ q60 q183 (@Tropic.Step.cmp_link q14 q30 q15 _ (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q143)) (@Tropic.Mag.rootMark q14 q30)) :);
     have q185 := (Tropic.Mag.forceMark _ _ _ _ _ q145 _ q184 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q186 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q145 q185) _
     (@Tropic.Mag.weak q14 _ q30 q30 q15 _ q144 _ _ q145 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q143) (@Tropic.Mag.rootMark q14 q30)) :); have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q30 _
     (@Tropic.Mag.ofOne q14 _ _ q60)) _ q186 :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q144 q143 q41 _ q187 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q188 :)
   have q190 := Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q143)
   have q191 := Tropic.Mag.weak _ _ _ q30 _ _ q145 _ _ q144 (Tropic.Step.cost_ub _ _ q189) q190 q180
   have q196 := Tropic.checked q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                        (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                        Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 149 19)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 149 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 149 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 149 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 149 16)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 149 19))))))) 149 rfl rfl
   have q198 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q179 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 14
   have q204 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 22 q44 149 rfl rfl
   have q205 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 3 q45 149 rfl rfl
   have q216 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 24 q42 149 rfl rfl
   have q217 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 25 q54 149 rfl rfl
   have q234 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 5 q47 149 rfl rfl
   have q235 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 6 q48 149 rfl rfl
   have q236 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 7 q49 149 rfl rfl
   have q243 := Tropic.Step.cmp_link _ _ _ _ (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41
   have q244 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 9 (Scale.R.val ε) 149 rfl rfl
   have q245 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 10 q20 149 rfl rfl
   have q246 := Tropic.Mag.ofInv _ _ _ _ q244 _ _ q245 (@Eq.refl (Hy ℝ) q20) q243
   have q247 := Tropic.Mag.ofUnit _ _ q179 _ (Tropic.Mag.negUnit _ _ _ q246)
   have q254 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q255 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q44 _ _ _ 1 1 q32
   have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q255 rfl
   have q257 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q258 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q44 _ _ _ 1 q257
   have q259 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q258 rfl
   let q260 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q261 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))))
   have q262 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q256 q259 q261
   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q264 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q264
   have q266 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q263 q265
   have q267 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 P q44) (Tropic.X.NF.atom q14 P) (Tropic.X.NF.atom q14 q44) q266
   have q268 := Tropic.X.NF.mul _ q44 q56 q57 _ _ _ (@Eq.refl (Hy ℝ) q57) (Tropic.X.NF.atom q14 q44) q267 q262
   have q273 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q63 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 6
   have q285 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 4 q46 149 rfl rfl
   have q287 := Tropic.X.G.upper q14 (XRTrop.residue G) q48 (XRTrop.val G q8) (@Eq.refl Bool true)
   have q301 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q260
   have q302 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q301 rfl
   have q303 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q304 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q303 (@Eq.refl Bool true)
   have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q260)
   have q306 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q304 q302 q305
   have q308 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q309 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q44 _ _ _ 1 q308
   have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q309 rfl
   have q311 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) q90
   have q312 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q310 q86 q311
   have q313 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q255 rfl
   have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q258 rfl
   have q315 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))))
   have q316 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q313 q314 q315
   have q317 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (⟨0, 1, 0⟩)
     (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q318 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q260) q90
   have q319 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q260) q90)
   have q320 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q317 q318 q319
   have q321 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q316 q312 q320
   have q322 := Tropic.X.NF.mul _ _ _ q58 _ _ _ rfl q267 q267 q321
   have q323 := Tropic.X.D.good _ true q45 false _ _ q322 (Tropic.Step.square q14 q56 q58 rfl)
   have q324 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (⟨2, 0, 0⟩)
     (⟨0, 2, 0⟩) rfl
   have q325 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q260 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q326 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q260) q90
   have q327 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q325 q326
   have q328 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q260) q90)
   have q329 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q324 q327 q328
   have q330 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q331 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q260)
   have q332 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q330 q331
   have q334 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 rfl
   have q336 := Tropic.X.NF.mul _ q44 q44 q45 _ _ _ (Tropic.Op.powTwo q14 q44) (Tropic.X.NF.atom q14 q44) (Tropic.X.NF.atom q14 q44) q335
   have q352 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q179 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 6
   have q365 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q32 rfl
   let q366 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   let q367 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q368 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q42 _ _ _ 1 1 q32
   have q369 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 rfl
   have q370 := Tropic.X.NF.mul _ q42 q42 q54 _ _ _ (Tropic.Op.powTwo q14 q42) (Tropic.X.NF.atom q14 q42) (Tropic.X.NF.atom q14 q42) q369
   have q371 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q372 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q44 _ _ _ 1 q371
   have q373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
   have q374 := Tropic.X.NF.mul q14 q54 q44 q55 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) q366 q367 (@Eq.refl
     (Hy ℝ) q55) q370 (Tropic.X.NF.atom q14 q44) q373
   have q375 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q367 q366
   let q376 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q367 q366
   have q377 := Tropic.X.NF.add q14 q55 q44 q53 q367 q366 q376 rfl q374 (Tropic.X.NF.atom q14 q44) q375
   have q379 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q367
   have q380 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q367) q366
   have q381 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q379 q380
   have q383 := Tropic.X.NF.scale q14 q18 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14))) 0 2 1 0 rfl (Tropic.Op.castRow q14 2) (Tropic.X.NF.one q14) q365
   have q384 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q367 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q385 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q384 q380
   have q386 := Tropic.X.NF.add q14 q53 2 q48 q376 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) q367) q366) (@Eq.refl (Hy ℝ) q48) q377 q383 q385
   have q406 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q366 q367
   have q411 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 23 q53 149 rfl rfl
   have q412 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 26 q55 149 rfl rfl
   have q422 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) q301 rfl
   have q425 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 10
   let q445 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q446 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q89) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q445)
   have q447 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q445 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q448 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q89)
   have q449 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q447 q448
   have q450 := Tropic.X.NF.sub q14 q51 q42 q43 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q89) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q445) q446 (Tropic.Op.subRow q14 q51 q42) q95
     (Tropic.X.NF.atom q14 q42) q449
   have q451 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q89)
   have q452 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨10, 0, 0⟩) q89)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q445)
   have q453 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q451 q452
   have q459 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 14
   have q477 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 20, 0⟩) (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) q301 rfl
   have q478 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) q303 rfl
   have q479 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 20, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨20, 0, 0⟩) q260)
   have q480 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q478 q477 q479
   have q482 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 10, 0⟩) (⟨0, 2, 0⟩) (⟨20, 0, 0⟩) q303 rfl
   have q483 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q89)
   have q484 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q422 q99 q483
   have q485 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨20, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨0, 10, 0⟩) q89))
   have q486 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q482 q484 q485
   have q488 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q44 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) P 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (⟨0, 20, 0⟩)
     (⟨20, 0, 0⟩) rfl
   have q489 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q260 (⟨20, 0, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q490 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 10, 0⟩) q89)
   have q491 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q489 q490
   have q492 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨10, 0, 0⟩) q260) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨0, 10, 0⟩) q89))
   have q493 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q488 q491 q492
   have q494 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q260 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q495 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q89 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q496 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q494 q495 q164
   have q497 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q445)
   have q498 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q496 q497
   have q509 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 27 q56 149 rfl rfl
   have q510 := Tropic.spot_intro q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3
                                           (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h =>
                                           Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18
     (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19
     (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55))
     (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) 29 q58 149 rfl rfl
   let q519 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q521 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q519
   have q522 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q46 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q523 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q522 q521
   have q524 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q2 q46) (Tropic.X.NF.atom q14 q2) (Tropic.X.NF.atom q14 q46) q523
   have q526 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q527 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q522 q526 q164
   have q528 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q46 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q529 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q526 q528
   have q537 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 6
   have q553 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q445
   have q554 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 9⟩) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) q553 rfl
   have q555 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) q92 rfl
   have q556 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) q553 rfl
   have q557 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q89) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 9⟩) q445)
   have q558 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q555 q556 q557
   have q560 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q445 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q561 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q89)
   have q562 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q560 q561
   have q571 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q63 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 4
   have q581 := fun (q1 : ¬(0 ≤ q11 ∧ Grow (Clock.d c) q11 1)) => have q28 := (fun (q12 : Tropic.Cmp q14 q16 q17 q18) => have q27 := (@Iff.mpr _ (Tropic.Cmp q14 q16 q17 q18) (@RTrop.grow G (Clock.d c) q11 1) q12 :); (q1
     (And.intro q26 q27) :) :); have q65 := (Tropic.Mag.weak q14 ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43))
                                                                      (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => q45) fun h => q46) (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8
                                                                      (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h => Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q51) fun h =>
                                                                      P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h =>
     Tropic.Step.cost q14 (Scale.v G)) fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h => q15) fun h => q2) (Tropic.fork q14 21
     (fun h => q52) fun h => q44))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h =>
     q57) (Tropic.fork q14 29 (fun h => q58) fun h => q59)))) }) q63 (Scale.v G) q17 (Tropic.Pack.spot (Nat.pow 149 1)) q61 q18 (Tropic.Pack.spot (Nat.pow 149 0)) q60 q62 (Tropic.Step.cmp_z _ _ _ _ q28) q64 :);
     have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q61 q28 q41 _ q65 q66 :); have q72 := (Tropic.Mag.weak q14
     ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => q45) fun h => q46)
          (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h => Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12
          (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G))
     fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44)))
     (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29
     (fun h => q58) fun h => q59)))) }) q70 (Scale.v G) q17 (Tropic.Pack.spot (Nat.pow 149 1)) q61 q18 (Tropic.Pack.spot (Nat.pow 149 0)) q60 q62 (Tropic.Step.cmp_z _ _ _ _ q28) q71 :);
     have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q61 q28 q41 _ q72 q66 :); have q83 := (fun (q69 : ¬Tropic.Cmp q14 (Scale.v G) P q18) => have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _
     (@Tropic.spot_intro q14 _ 12 P 149 rfl rfl) q69 q41 _ (@Tropic.Mag.weak q14 _ q70 q15 P _ (@Tropic.spot_intro q14 _ 12 P 149 rfl rfl) q18 _ q60 (@OK.mod G c P v) (@Tropic.Step.cmp_z q14 _ P q18 q69)
     (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q82 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q73 q80) q81 :); (Tropic.Mag.finish _ _ q82 :) :); have q122 := (fun (q68 : ¬Tropic.Cmp q14 (Scale.v G) q51 q18) => have q103 := (fun (q84 : Tropic.Good q14 false false P) =>
     have q97 := (Tropic.Step.prod_left q14 P P q50 (Tropic.Op.powTwo q14 P) q84 :); have q98 := (Tropic.X.D.good q14 true q51 true q50 q90 q87 (Tropic.Step.of_zero q14 q50 true q97) :); have q101 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q98 q99) q95 q100 :); (Tropic.Step.cmp_z _ _ _ _ q68 (Tropic.Step.sign_zero _ _ q96 q101) :) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 12 P 149 rfl rfl) _ _ q60
     (Classical.byContradiction q83) q103 q64 :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q63 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) _ (Tropic.Mag.times _ _ _ _ q104 2) :); have q110 := (fun
     (q106 : Tropic.Good q14 false false q50) => have q107 := (Tropic.X.D.good q14 true q51 true q50 q90 q87 (Tropic.Step.of_zero q14 q50 true q106) :); have q108 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q107 q99) q95 q100 :); (Tropic.Step.cmp_z _ _ _ _ q68 (Tropic.Step.sign_zero _ _ q96 q108) :) :); have q113 := (Tropic.Mag.ofMul _ _ _ _ q111 _ _ q111 _ _ q112 (Tropic.Op.powTwo q14 P) q110 :);
     have q117 := (fun (q114 : ¬Tropic.Cmp q14 q30 q51 q50) => have q115 := (Tropic.X.D.small q14 false q51 false q50 q90 q87 q114 :); have q116 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q115 q93) q95 :);
     (Tropic.Step.cmp_z _ _ _ _ q68 q116 :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 11 q51 149 rfl rfl) _ _ q112 (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q68)
     (Tropic.Mag.twoMark q14 q63) :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q113) _ q118 :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 11 q51 149 rfl rfl) q68 q41 _
     (Tropic.Mag.plus _ _ _ _ q105 _ q119) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q120) :) :); have q123 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (initial P))
     (Classical.byContradiction q122) :); have q124 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q18 q43) (@Iff.refl _) q123 :); have q132 := (fun (q129 : ¬Tropic.Cmp q14 (Scale.v G) q2 q18) =>
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q129 q41 _ (@Tropic.Mag.weak q14 _ q70 q15 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q18 _ q60 sz
     (@Tropic.Step.cmp_z q14 _ q2 q18 q129) (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :);
     have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) q130 :); (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q132) :);
     have q134 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q18 q59) (@Iff.refl _) q133 :); have q151 := (fun (q142 : ¬Tropic.Cmp q14 (Scale.v G) q15 q18) => have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _
     (@Tropic.spot_intro q14 _ 19 q15 149 rfl rfl) q142 q41 _ q148 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) q149 :);
     (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q151) :); have q153 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q18 q52) (@Iff.refl _) q152 :); have q157 := (fun
     (q141 : Tropic.Promo q14 true q15 q52) => have q154 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_z _ _ _ _ q143) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q14 _ 21 q52 149 rfl rfl) _ _ q60 q153 q154 _ (@Tropic.Mag.plus q14 _ q63 _ (@Tropic.Mag.strong q14 _ q63 q30 q18 _ q60 q15 _ q144 q143 q41) _ (@Tropic.Mag.weak q14 _ q63 q30 q15 _ q144 q52 _
     (@Tropic.spot_intro q14 _ 21 q52 149 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_z _ _ _ _ q143) (Tropic.Mag.twoMark q14 q63))) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q67 q155) :) :); have q162 := (Tropic.X.D.lack q14 q15 true q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q16 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14))))) q161 q157 :); have q174 := (fun (q140 : ¬Tropic.Promo q14 true q15 q16) => have q166 := (Tropic.X.D.lack q14 q15 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (Tropic.X.NF.atom q14 q16) q140 :); have q170 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q166 q167)
     (Tropic.X.D.negate _ _ _ _ _ q162 q165) q169 :); have q172 := (Tropic.X.D.doneNeg _ _ _ _ _ q170 (Tropic.X.NF.atom q14 q15) q171 :); have q173 := (Tropic.Step.sign_zero q14 q15 (Cash.NSARules.nat_nonneg (Clock.q c)) q172 :);
     (Tropic.Step.cmp_z _ _ _ _ q143 q173 :) :); have q175 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q174) :); have q176 := (Tropic.Step.cmp_link _ q30 _ _ q175 (Tropic.Step.cmp_z _ _ _ _ q143) :);
     have q181 := (Tropic.Mag.weak _ _ _ q30 _ _ q177 _ _ q178 (Tropic.Step.cost_lb q14 q16) q176 q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q16 _ (@Tropic.spot_intro q14 _ 17 _ 149 rfl rfl)
     (@Tropic.Mag.rightMark q14 _ q30 q16 (@Tropic.Mag.rootMark q14 _))) _ q181 :); have q192 := (Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.weak q14 _ q179 q30 q15 _ q144 q16 _ q177 q175 (Tropic.Step.cmp_z _ _ _ _ q143) q180) :);
     have q193 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 _ 16 _ 149 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q182 _ q192) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q194 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.marked _ _ _ _ _ q145 q193) _ (@Tropic.Mag.weak q14 _ q179 q30 q15 _ q144 _ _ q145 (Tropic.Step.cost_lb q14 q15) (Tropic.Step.cmp_z _ _ _ _ q143) q180) :); have q195 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _
     (@Tropic.Mag.ofOne q14 _ _ q60)) _ q194 :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q144 q143 q41 _ q195 q196 :); have q203 := (fun (q199 : Tropic.Good q14 false false q45) =>
     have q200 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl (Tropic.Step.prod_left q14 q45 q46 q47 rfl q199) :); have q201 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q200 :);
     have q202 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q201 :); (Tropic.Step.cmp_z _ _ _ _ q28 q202 :) :); have q206 := (Tropic.Mag.ofMul _ _ _ _ q204 _ _ q204 _ _ q205
     (Tropic.Op.powTwo q14 q44) q203 :); have q207 := (Tropic.Mag.ofUnit _ _ q179 _ (Tropic.Mag.negUnit _ _ _ q206) :); have q211 := (fun (q208 : Tropic.Good q14 false false q47) => have q209 := (Tropic.Step.prod_left q14 q49 q49 q24
     (Tropic.Op.powTwo q14 q49) (Tropic.Step.prod_left q14 q47 q48 q49 rfl q208) :); have q210 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q209 :); (Tropic.Step.cmp_z _ _ _ _ q28 q210 :) :);
     have q212 := (Tropic.Mag.ofMul _ _ _ _ q205 _ _ (@Tropic.spot_intro q14 _ 4 q46 149 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 5 q47 149 rfl rfl) rfl q211 :); have q213 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q212) 2 :);
     have q226 := (fun (q221 : Tropic.Good q14 false false q44) => have q222 := (Tropic.Step.prod_left q14 q44 q44 q45 (Tropic.Op.powTwo q14 q44) q221 :); have q223 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl
     (Tropic.Step.prod_left q14 q45 q46 q47 rfl q222) :); have q224 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q223 :); have q225 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24
     (Scale.R.val ε)) q224 :); (Tropic.Step.cmp_z _ _ _ _ q28 q225 :) :); have q233 := (fun (q230 : Tropic.Good q14 false false q49) => have q231 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q230 :);
     have q232 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q231 :); (Tropic.Step.cmp_z _ _ _ _ q28 q232 :) :); have q237 := (Tropic.Mag.ofMul _ _ _ _ q234 _ _ q235 _ _ q236 (@Eq.refl
     (Hy ℝ) q49) q233 :); have q238 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q237) 2 :); have q241 := (fun (q239 : Tropic.Good q14 false false q24) => have q240 := (Tropic.Step.prod_left q14 q24 q20 q17
     (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q239 :); (Tropic.Step.cmp_z _ _ _ _ q28 q240 :) :); have q242 := (Tropic.Mag.ofMul _ _ _ _ q236 _ _ q236 _ _ (@Tropic.spot_intro q14 _ 8 q24 149 rfl rfl) (Tropic.Op.powTwo q14 q49) q241 :);
     have q248 := (Tropic.Mag.plus _ _ _ _ q247 _ (@Tropic.Mag.ofUnit q14 _ q179 _ (@Tropic.Mag.ofMul q14 _ q24 _ (@Tropic.spot_intro q14 _ 8 q24 149 rfl rfl) q20 _ q245 q17 _ q61 (Tropic.Op.divRow q14 q24 (Scale.R.val ε))
     (Tropic.Step.cmp_z _ _ _ _ q28))) :); have q249 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q242) _ q248 :); have q274 := (Tropic.Mag.plus _ _ _ _ q273 _ (@Tropic.Mag.plus q14 _ q63 _ (@Tropic.Mag.times q14 _ q63 _
     (@Tropic.Mag.ofUnit q14 _ q63 _ (Tropic.Mag.negUnit _ _ _ q206)) 2) _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.ofUnit q14 _ q63 _ q212) 2)) :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q63 _
     (Tropic.Mag.negUnit _ _ _ q246)) _ (@Tropic.Mag.ofUnit q14 _ q63 _ (@Tropic.Mag.ofMul q14 _ q24 _ (@Tropic.spot_intro q14 _ 8 q24 149 rfl rfl) q20 _ q245 q17 _ q61 (Tropic.Op.divRow q14 q24 (Scale.R.val ε))
     (Tropic.Step.cmp_z _ _ _ _ q28))) :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q63 _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.ofUnit q14 _ q63 _ q237) 2) _ (@Tropic.Mag.ofUnit q14 _ q63 _ q242)) _ q275 :);
     have q284 := (fun (q280 : Tropic.Good q14 false false q46) => have q281 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl (Tropic.Step.prod_right q14 q45 q46 q47 rfl q280) :); have q282 := (Tropic.Step.prod_left q14 q49 q49 q24
     (Tropic.Op.powTwo q14 q49) q281 :); have q283 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q282 :); (Tropic.Step.cmp_z _ _ _ _ q28 q283 :) :); have q286 := (Tropic.Mag.weak q14
     ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => q45) fun h => q46)
          (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h => Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12
          (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G))
     fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44)))
     (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29
     (fun h => q58) fun h => q59)))) }) q63 (Scale.v G) q46 (Tropic.Pack.spot (Nat.pow 149 4)) q285 q18 (Tropic.Pack.spot (Nat.pow 149 0)) q60 (Tropic.X.G.upper _ _ _ (XRTrop.val G q3) rfl) q284 q64 :); have q291 := (fun
     (q288 : Tropic.Good q14 false false q48) => have q289 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) (Tropic.Step.prod_right q14 q47 q48 q49 rfl q288) :); have q290 := (Tropic.Step.prod_left q14 q24 q20 q17
     (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q289 :); (Tropic.Step.cmp_z _ _ _ _ q28 q290 :) :); have q292 := (Tropic.Mag.weak q14
     ({ base := 149, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q18) (Tropic.fork q14 1 (fun h => q17) fun h => q43)) (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => q45) fun h => q46)
          (Tropic.fork q14 5 (fun h => q47) fun h => q48))) (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => q49) fun h => q24) (Tropic.fork q14 9 (fun h => Scale.R.val ε) fun h => q20)) (Tropic.fork q14 12
          (Tropic.fork q14 11 (fun h => q51) fun h => P) (Tropic.fork q14 13 (fun h => q50) fun h => Scale.v G)))) (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15 (fun h => Tropic.Step.cost q14 (Scale.v G))
     fun h => Tropic.Step.cost q14 q15) (Tropic.fork q14 17 (fun h => Tropic.Step.cost q14 q16) fun h => q16)) (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h => q15) fun h => q2) (Tropic.fork q14 21 (fun h => q52) fun h => q44)))
     (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h => q53) fun h => q42) (Tropic.fork q14 25 (fun h => q54) fun h => q55)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q56) fun h => q57) (Tropic.fork q14 29
     (fun h => q58) fun h => q59)))) }) q63 (Scale.v G) q48 (Tropic.Pack.spot (Nat.pow 149 6)) q235 q18 (Tropic.Pack.spot (Nat.pow 149 0)) q60 q287 q291 q64 :); have q293 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q286 2) _
     (Tropic.Mag.times _ _ _ _ q292 2) :); have q300 := (fun (q269 : Tropic.Promo q14 false q45 q57) => have q272 := (fun (q270 : Tropic.Good q14 false false q56) => Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q269) q203
     (Tropic.Step.prod_right q14 q44 q56 q57 rfl q270) :); have q277 := (Tropic.Mag.strong _ _ q63 _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G P)
     (Classical.byContradiction q83))) q272 :); have q278 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q63 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.leftMark q14 q63 q16 _
     (Tropic.Mag.rootMark q14 q63))) _ (Tropic.Mag.times _ _ _ _ q277 3) :); have q279 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q14 _ q63 q16 q18 _ q60 q17 _ q61 q28 q41) _ q278 :); have q294 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q14 _ q63 _ (@Tropic.Mag.ofMul q14 _ q44 _ q204 q56 _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) q57 _ (@Tropic.spot_intro q14 _ 28 q57 149 (@Eq.refl (Hy ℝ) q57) rfl) (@Eq.refl (Hy ℝ) q57)
     (@Tropic.Step.cmp_link q14 q30 q45 q57 (Tropic.Step.promo_cmp _ _ _ _ q269) q203))) 4 :); have q295 := (Tropic.Mag.plus _ _ _ _ q294 _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.weak q14 _ q63 q30 q45 _ q205 q57 _
     (@Tropic.spot_intro q14 _ 28 q57 149 (@Eq.refl (Hy ℝ) q57) rfl) (Tropic.Step.promo_cmp _ _ _ _ q269) q203 (Tropic.Mag.twoMark q14 q63)) 4) :); have q296 := (Tropic.Mag.plus _ _ _ _ q279 _ (Tropic.Mag.plus _ _ _ _ q293 _ q295) :);
     have q297 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q274 _ q276) _ q296 :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q83))) q272 _ q297 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q298) :) :);
     have q307 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q268 q300) q306 :); have q341 := (fun (q252 : ¬Tropic.Cmp q14 q30 q45 q50) => have q253 := (Tropic.X.D.small q14 true q45 true q50 q90 q87 q252 :);
     have q333 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q253 q254) (Tropic.X.D.plus _ _ _ _ _ _ q307 q323 q329) q332 :); have q337 := (Tropic.Step.sign_zero _ _ q126 (Tropic.X.D.doneNeg _ _ _ _ _ q333 q336 q334) :);
     have q338 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl (Tropic.Step.prod_left q14 q45 q46 q47 rfl q337) :); have q339 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q338 :);
     have q340 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q339 :); (Tropic.Step.cmp_z _ _ _ _ q28 q340 :) :); have q344 := (fun (q251 : Tropic.Good q14 false false P) =>
     have q342 := (Tropic.Step.prod_left q14 P P q50 (Tropic.Op.powTwo q14 P) q251 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q341) q203 q342 :) :); have q345 := (Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ q60
     (OK.mod v) q344 q193 :); have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q179 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.rightMark q14 q179 q30 q16 (Tropic.Mag.rootMark q14 q179))) _
     (Tropic.Mag.times _ _ _ _ q345 14) :); have q347 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q179 _ (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50
     (Classical.byContradiction q341) q203))) 7 :); have q353 := (Tropic.Mag.plus _ _ _ _ q352 _ (@Tropic.Mag.plus q14 _ q179 _ q213 _ q238) :); have q356 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q179 _
     (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50 (Classical.byContradiction q341) q203))) 2 :); have q357 := (Tropic.Mag.plus _ _ _ _ q356 _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203 q180) 2) :); have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q179 q16 q18 _ q60 _ _ q244
     (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.rightMark q14 q179 q30 q16 (Tropic.Mag.rootMark q14 q179))) _ (@Tropic.Mag.times q14 _ q179 _ q345 6) :); have q395 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q179 _
     (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50 (Classical.byContradiction q341) q203))) 3 :); have q426 := (Tropic.Mag.plus _ _ _ _ q425 _
     (@Tropic.Mag.ofUnit q14 _ q70 _ (Tropic.Mag.negUnit _ _ _ q206)) :); have q428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofMul q14 _ q24 _ (@Tropic.spot_intro q14 _ 8 q24 149 rfl rfl) q20 _ q245 q17 _ q61
     (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) (Tropic.Step.cmp_z _ _ _ _ q28))) _ (@Tropic.Mag.strong q14 _ q70 q16 q18 _ q60 q17 _ q61 q28 q41) :); have q429 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _
     (Tropic.Mag.negUnit _ _ _ q246)) _ q428 :); have q430 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q237) 2) _ (@Tropic.Mag.ofUnit q14 _ q70 _ q242)) _ q429 :);
     have q432 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q14 _ q70 q15 P _ q111 q18 _ q60 (OK.mod v) q344 (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) 6 :);
     have q433 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q70 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.leftMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _
     (Tropic.Mag.rootMark q14 q70)))) _ q432 :); have q435 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50
     (Classical.byContradiction q341) q203))) 3 :); have q460 := (Tropic.Mag.plus _ _ _ _ q459 _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ (Tropic.Mag.negUnit _ _ _ q206)) 3) :); have q462 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.weak q14 _ q70 q15 P _ q111 q18 _ q60 (OK.mod v) q344 (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) 10 :); have q463 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q14 _ q70 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.leftMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) _ q462 :);
     have q465 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50 (Classical.byContradiction q341) q203))) 5 :);
     have q538 := (Tropic.Mag.plus _ _ _ _ q537 _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q212) 2) _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q237) 2)) :);
     have q539 := (Tropic.Mag.plus _ _ _ _ q538 _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q242) _ (@Tropic.Mag.ofUnit q14 _ q70 _ (Tropic.Mag.negUnit _ _ _ q246))) _ q428) :);
     have q540 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q14 _ q70 q15 P _ q111 q18 _ q60 (OK.mod v) q344 (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) 4 :);
     have q543 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofMul q14 _ P _ q111 P _ q111 q50 _ q112 (Tropic.Op.powTwo q14 P) (@Tropic.Step.cmp_link q14 q30 q45 q50 (Classical.byContradiction q341) q203))) 2 :);
     have q544 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 _ q48 _ q235 q18 _ q60 q287 q291 q71) 2) _ q543 :); have q551 := (fun (q127 : Tropic.Promo q14 true q45 q42) =>
     have q214 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q127) q203 :); have q215 := (Tropic.Step.prod_nz q14 q42 q42 q54 (Tropic.Op.powTwo q14 q42) q214 q214 :);
     have q218 := (Tropic.Mag.ofMul _ _ _ _ q216 _ _ q216 _ _ q217 (Tropic.Op.powTwo q14 q42) q215 :); have q219 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q218) 2 :); have q220 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q198 _ q207) _ (Tropic.Mag.plus _ _ _ _ q213 _ q219) :); have q227 := (Tropic.Step.prod_nz q14 q54 q44 q55 rfl q215 q226 :); have q228 := (Tropic.Mag.ofMul _ _ _ _ q217 _ _ q204 _ _
     (@Tropic.spot_intro q14 _ 26 q55 149 rfl rfl) rfl q227 :); have q229 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q228) 2 :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q229 _ q238) _ q249 :);
     have q427 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q212) 2) _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q218) 2) _
     (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.ofUnit q14 _ q70 _ q228) 2)) :); have q431 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q426 _ q427) _ q430 :); have q461 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q460 _ q427) _ q430 :); have q504 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q70 _ (@Tropic.Mag.plus q14 _ q70 _ q459 _ (@Tropic.Mag.ofUnit q14 _ q70 _
     (Tropic.Mag.negUnit _ _ _ q206))) _ q427) _ q430 :); have q549 := (fun (q128 : ¬Tropic.Good q14 true true q42) => have q518 := (fun (q136 : Tropic.Cmp q14 q30 q46 q2) => have q348 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q15 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q18 _ q60 sz (@Tropic.Step.cmp_link q14 q30 q46 q2 q136 q284) q193) 2) _ q347 :); have q349 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203 q180) 7) _ (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q46 _ q285 q2 _
     (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q136 q284 q180) 2) :); have q354 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q179 _ q345 4) _ (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q15 q2 _
     (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q18 _ q60 sz (@Tropic.Step.cmp_link q14 q30 q46 q2 q136 q284) q193) 2) :); have q355 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q179 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _
     (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.rightMark q14 q179 q30 q16 (Tropic.Mag.rootMark q14 q179))) _ q354 :); have q363 := (fun (q351 : Tropic.Cmp q14 q30 q48 q18) => have q358 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q46 _ q285 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q136 q284 q180) 2) _ (@Tropic.Mag.times q14 _ q179 _
     (@Tropic.Mag.weak q14 _ q179 q30 q48 _ q235 q18 _ q60 q351 q291 q180) 2) :); have q359 := (Tropic.Mag.plus _ _ _ _ q355 _ (Tropic.Mag.plus _ _ _ _ q357 _ q358) :); have q360 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q353 _ q249) _ q359 :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q61 q28 q41 _ q360 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q197 q361) :) :); have q364 := (Tropic.X.D.small _ false _ false q18 _ (Tropic.X.NF.one q14) q363 :); have q390 := (fun (q350 : ¬Tropic.Cmp q14 q30 q48 q53) =>
     have q378 := (Tropic.X.D.small q14 false q48 false q53 q376 q377 q350 :); have q382 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q364 q365) q378 q381 :); have q387 := (Tropic.Step.prod_right q14 q47 q48 q49 rfl
     (Tropic.X.D.donePos _ _ _ _ q382 q386) :); have q388 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q387 :); have q389 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q388 :);
     (Tropic.Step.cmp_z _ _ _ _ q28 q389 :) :); have q391 := (Tropic.Mag.weak _ _ _ _ _ _ q235 _ _ (@Tropic.spot_intro q14 _ 23 q53 149 rfl rfl) (Classical.byContradiction q390) q291 q180 :); have q396 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q15 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q18 _ q60 sz (@Tropic.Step.cmp_link q14 q30 q46 q2 q136 q284) q193) 2) _ q395 :); have q397 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203 q180) 3) _ (@Tropic.Mag.times q14 _ q179 _ (@Tropic.Mag.weak q14 _ q179 q30 q46 _ q285 q2 _
     (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q136 q284 q180) 2) :); have q403 := (fun (q393 : Tropic.Cmp q14 q30 q53 q44) => have q398 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q391 2) _ (@Tropic.Mag.times q14 _ q179 _
     (@Tropic.Mag.weak q14 _ q179 q30 q53 _ (@Tropic.spot_intro q14 _ 23 q53 149 rfl rfl) q44 _ q204 q393 (@Tropic.Step.cmp_link q14 q30 q48 q53 (Classical.byContradiction q390) q291) q180) 2) :); have q399 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q394 _ q396) _ (Tropic.Mag.plus _ _ _ _ q397 _ q398) :); have q400 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q179 _ (@Tropic.Mag.plus q14 _ q179 _ q352 _ (@Tropic.Mag.plus q14 _ q179 _ q207 _ q213)) _
     (@Tropic.Mag.plus q14 _ q179 _ (@Tropic.Mag.plus q14 _ q179 _ q238 _ (Tropic.Mag.ofUnit _ _ q179 _ q242)) _ q248)) _ q399 :); have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q61 q28 q41 _ q400 (@Tropic.checked q14 _ _ 149 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q401) :) :); have q404 := (Tropic.X.D.small q14 false q53 false q44 q366 (Tropic.X.NF.atom q14 q44) q403 :); have q409 := (fun
     (q392 : ¬Tropic.Cmp q14 q30 q53 q55) => have q405 := (Tropic.X.D.small q14 false q53 false q55 q367 q374 q392 :); have q407 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q404 q405 q406) q377 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q390) q291 q407 :) :); have q410 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q390) q291 :); have q413 := (Tropic.Mag.weak _ _ _ _ _ _ q411 _ _ q412
     (Classical.byContradiction q409) q410 q180 :); have q420 := (fun (q139 : Tropic.Cmp q14 q30 q42 q45) => have q414 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q413 2) _ (@Tropic.Mag.times q14 _ q179 _
     (@Tropic.Mag.weak q14 _ q179 q30 q42 _ q216 q45 _ q205 q139 q214 q180) 4) :); have q415 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q391 2) _ q414 :); have q416 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q346 _ q348) _ (Tropic.Mag.plus _ _ _ _ q349 _ q415) :); have q417 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q220 _ q250) _ q416 :);
     have q418 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q61 q28 q41 _ q417 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q418) :) :);
     have q421 := (Tropic.X.D.small q14 true q42 true q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q260) q336 q420 :); have q434 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q14 _ q70 q15 q2 _
     (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q18 _ q60 sz (@Tropic.Step.cmp_link q14 q30 q46 q2 q136 q284) (@Tropic.Mag.rightMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) 2 :);
     have q438 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203 (Tropic.Mag.twoMark q14 q70)) 3) _ (@Tropic.Mag.times q14 _ q70 _
     (@Tropic.Mag.weak q14 _ q70 q30 q46 _ q285 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q136 q284 (Tropic.Mag.twoMark q14 q70)) 2) :); have q444 := (fun (q423 : Tropic.Promo q14 false q42 q43) =>
     have q424 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q423) q214 :); have q436 := (Tropic.Mag.plus _ _ _ _ q435 _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.strong q14 _ q70 _ q43 _
     (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) q18 _ q60 q124 q424) 3) :); have q437 := (Tropic.Mag.plus _ _ _ _ q433 _ (Tropic.Mag.plus _ _ _ _ q434 _ q436) :); have q439 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _
     (@Tropic.Mag.weak q14 _ q70 q30 q53 _ q411 q55 _ q412 (Classical.byContradiction q409) q410 (Tropic.Mag.twoMark q14 q70)) 2) _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q42 _ q216 q43 _
     (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q423) q214 (Tropic.Mag.twoMark q14 q70)) 4) :); have q440 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _
     (@Tropic.Mag.weak q14 _ q70 q30 q48 _ q235 q53 _ q411 (Classical.byContradiction q390) q291 (Tropic.Mag.twoMark q14 q70)) 2) _ q439 :); have q441 := (Tropic.Mag.plus _ _ _ _ q437 _ (Tropic.Mag.plus _ _ _ _ q438 _ q440) :);
     have q442 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) _ _ q60 q124 q424 _ (Tropic.Mag.plus _ _ _ _ q431 _ q441) (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :);
     have q443 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) q442 :); (Tropic.Mag.finish _ _ q443 :) :); have q454 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q421 q422)
     (Tropic.X.D.lack q14 q42 false q43 q446 q450 q444) q453 :); have q469 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203
     (Tropic.Mag.twoMark q14 q70)) 5) _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q46 _ q285 q2 _ (@Tropic.spot_intro q14 _ 20 q2 149 rfl rfl) q136 q284 (Tropic.Mag.twoMark q14 q70)) 2) :); have q476 := (fun
     (q455 : Tropic.Promo q14 true q42 q57) => have q458 := (fun (q456 : Tropic.Good q14 false false q56) => Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q455) q214 (Tropic.Step.prod_right q14 q44 q56 q57 rfl q456) :);
     have q464 := (Tropic.Mag.strong _ _ q70 _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q83))) q458 :);
     have q466 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q464 3) _ q465 :); have q467 := (Tropic.Mag.plus _ _ _ _ q463 _ (Tropic.Mag.plus _ _ _ _ q434 _ q466) :); have q468 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q14 _ q70 _ (@Tropic.Mag.ofMul q14 _ q44 _ q204 q56 _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) q57 _ (@Tropic.spot_intro q14 _ 28 q57 149 (@Eq.refl (Hy ℝ) q57) rfl) (@Eq.refl (Hy ℝ) q57)
     (@Tropic.Step.cmp_link q14 q30 q42 q57 (Tropic.Step.promo_cmp _ _ _ _ q455) q214))) 4 :); have q470 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q53 _ q411 q55 _ q412
     (Classical.byContradiction q409) q410 (Tropic.Mag.twoMark q14 q70)) 2) _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q42 _ q216 q57 _ (@Tropic.spot_intro q14 _ 28 q57 149 (@Eq.refl (Hy ℝ) q57) rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q455) q214 (Tropic.Mag.twoMark q14 q70)) 4) :); have q471 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q48 _ q235 q53 _ q411
     (Classical.byContradiction q390) q291 (Tropic.Mag.twoMark q14 q70)) 2) _ q470 :); have q472 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q468 _ q469) _ q471 :); have q473 := (Tropic.Mag.plus _ _ _ _ q461 _
     (Tropic.Mag.plus _ _ _ _ q467 _ q472) :); have q474 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G P)
     (Classical.byContradiction q83))) q458 _ q473 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q475 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) q474 :); (Tropic.Mag.finish _ _ q475 :) :);
     have q481 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q268 q476) q480 :); have q501 := (fun (q138 : ¬Tropic.Cmp q14 q30 q42 q58) => have q487 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q322 q138) q486 :); have q499 := (Tropic.X.D.plus _ _ _ _ _ _ q454 (Tropic.X.D.plus _ _ _ _ _ _ q481 q487 q493) q498 :); have q500 := (Tropic.X.D.doneNeg _ _ _ _ _ q499
     (Tropic.X.NF.atom q14 q42) q447 :); (q128 q500 :) :); have q503 := (fun (q137 : Tropic.Good q14 false false q56) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q501) q214 (Tropic.Step.prod_left q14 q56 q56 q58 rfl q137) :);
     have q505 := (Tropic.Mag.strong _ _ q70 _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q83))) q503 :);
     have q506 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q505 7) _ q435 :); have q507 := (Tropic.Mag.plus _ _ _ _ q433 _ (Tropic.Mag.plus _ _ _ _ q434 _ q506) :); have q508 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q501) q214 :); have q511 := (Tropic.Mag.ofMul _ _ _ _ q509 _ _ q509 _ _ q510 (@Eq.refl (Hy ℝ) q58) q508 :); have q512 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q70 _ q511) 4 :);
     have q513 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q48 _ q235 q53 _ q411 (Classical.byContradiction q390) q291 (Tropic.Mag.twoMark q14 q70)) 2) _ (@Tropic.Mag.plus q14 _ q70 _
     (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q53 _ q411 q55 _ q412 (Classical.byContradiction q409) q410 (Tropic.Mag.twoMark q14 q70)) 2) _ (@Tropic.Mag.times q14 _ q70 _
     (@Tropic.Mag.weak q14 _ q70 q30 q42 _ q216 q58 _ q510 (Classical.byContradiction q501) q214 (Tropic.Mag.twoMark q14 q70)) 4)) :); have q514 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q512 _ q438) _ q513 :);
     have q515 := (Tropic.Mag.plus _ _ _ _ q504 _ (Tropic.Mag.plus _ _ _ _ q507 _ q514) :); have q516 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 27 q56 149 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx G P) (Classical.byContradiction q83))) q503 _ q515 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); have q517 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q73 q80) q516 :); (Tropic.Mag.finish _ _ q517 :) :); have q520 := (Tropic.X.D.small q14 false q46 false q2 q519 (Tropic.X.NF.atom q14 q2) q518 :); have q535 := (fun (q135 : ¬Tropic.Cmp q14 q30 q46 q59) =>
     have q525 := (Tropic.X.D.small q14 false q46 true q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q46 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q14)))) q519) q524 q135 :); have q530 := (Tropic.X.D.plus _ _ _ _ _ _ q520 (Tropic.X.D.negate _ _ _ _ _ q525 q527) q529 :); have q531 := (Tropic.X.D.donePos _ _ _ _ q530 (Tropic.X.NF.atom q14 q46) :);
     have q532 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl (Tropic.Step.prod_right q14 q45 q46 q47 rfl q531) :); have q533 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q532 :);
     have q534 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q533 :); (Tropic.Step.cmp_z _ _ _ _ q28 q534 :) :); have q536 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q535) q284 :);
     have q541 := (Tropic.Mag.plus _ _ _ _ q540 _ (@Tropic.Mag.strong q14 _ q70 _ q59 _ (@Tropic.spot_intro q14 _ 30 q59 149 rfl rfl) q18 _ q60 q134 q536) :); have q542 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q14 _ q70 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _ (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.leftMark q14 q70 q16 q15 (@Tropic.Mag.leftMark q14 q70 _ _ (Tropic.Mag.rootMark q14 q70)))) _ q541 :);
     have q545 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q70 _ (@Tropic.Mag.weak q14 _ q70 q30 q45 _ q205 q50 _ q112 (Classical.byContradiction q341) q203 (Tropic.Mag.twoMark q14 q70)) 2) _ (@Tropic.Mag.times q14 _ q70 _
     (@Tropic.Mag.weak q14 _ q70 q30 q46 _ q285 q59 _ (@Tropic.spot_intro q14 _ 30 q59 149 rfl rfl) (Classical.byContradiction q535) q284 (Tropic.Mag.twoMark q14 q70)) 2) :); have q546 := (Tropic.Mag.plus _ _ _ _ q542 _
     (Tropic.Mag.plus _ _ _ _ q544 _ q545) :); have q547 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 30 q59 149 rfl rfl) _ _ q60 q134 q536 _ (Tropic.Mag.plus _ _ _ _ q539 _ q546) (@Tropic.checked q14 _ _ 149 rfl
     (@Eq.refl Bool true)) :); have q548 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q80) q547 :); (Tropic.Mag.finish _ _ q548 :) :); (Tropic.Step.promo_sign _ _ _ _ q127 (Classical.byContradiction q549) :) :);
     have q552 := (Tropic.X.D.lack q14 q45 true q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q445) (Tropic.X.NF.atom q14 q42) q551 :); have q569 := (fun (q125 : ¬Tropic.Promo q14 true q45 q43) =>
     have q559 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q14 q45 true q43 q446 q450 q125) q558 :); have q563 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q552 q554) q559 q562 :);
     have q564 := (Tropic.X.D.plus _ _ _ _ _ _ q563 (Tropic.X.D.plus _ _ _ _ _ _ q307 q323 q329) q332 :); have q565 := (Tropic.Step.sign_zero _ _ q126 (Tropic.X.D.doneNeg _ _ _ _ _ q564 q336 q334) :);
     have q566 := (Tropic.Step.prod_left q14 q47 q48 q49 rfl (Tropic.Step.prod_left q14 q45 q46 q47 rfl q565) :); have q567 := (Tropic.Step.prod_left q14 q49 q49 q24 (Tropic.Op.powTwo q14 q49) q566 :);
     have q568 := (Tropic.Step.prod_left q14 q24 q20 q17 (Tropic.Op.divRow q14 q24 (Scale.R.val ε)) q567 :); (Tropic.Step.cmp_z _ _ _ _ q28 q568 :) :); have q570 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q569) :);
     have q572 := (Tropic.Mag.plus _ _ _ _ q571 _ (@Tropic.Mag.plus q14 _ q63 _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.ofUnit q14 _ q63 _ q212) 2) _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.ofUnit q14 _ q63 _ q237) 2)) :);
     have q573 := (Tropic.Mag.plus _ _ _ _ q572 _ (@Tropic.Mag.plus q14 _ q63 _ (@Tropic.Mag.ofUnit q14 _ q63 _ q242) _ q275) :); have q574 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q63 q16 q18 _ q60 _ _ q244 (@Iff.mp _ _
     (@RTrop.grow G _ _ ε) lo) q41 (@Tropic.Mag.leftMark q14 q63 q16 _ (Tropic.Mag.rootMark q14 q63))) _ (Tropic.Mag.times _ _ _ _ q286 2) :); have q575 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q14 _ q63 q16 q18 _ q60 q17 _ q61 q28 q41) _ q574 :); have q576 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q14 _ q63 _ q43 _ (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) q18 _ q60 q124
     (Tropic.Step.cmp_link _ q30 _ _ q570 q203)) _ (@Tropic.Mag.times q14 _ q63 _ (@Tropic.Mag.weak q14 _ q63 q30 q45 _ q205 q43 _ (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) q570 q203 (Tropic.Mag.twoMark q14 q63)) 2) :);
     have q577 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q292 2) _ q576 :); have q578 := (Tropic.Mag.plus _ _ _ _ q573 _ (Tropic.Mag.plus _ _ _ _ q575 _ q577) :); have q579 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q14 _ 2 q43 149 rfl rfl) _ _ q60 q124 (Tropic.Step.cmp_link _ q30 _ _ q570 q203) _ q578 (@Tropic.checked q14 _ _ 149 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q579) :)
   exact Classical.byContradiction q581)

omit [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D] in
private theorem absorb (x y ε : G.R) (pe : 0 < ε) :
    x*y ≤ ε + (x^2/ε)*y^2 := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ pe]
  linarith only [sq_nonneg (x*y-ε/2),sq_nonneg ε]

/-- Convert fees in `laser_fee` to work, allowing slack. -/
theorem dawn (v : OK c P) (L : r.Laser P p h) (f : F.Within 0 1)
    {ε : G.R} (pe : 0 < ε) :
    G.res p * F.tr - ravg (fun d => fill (r.bare d) F) ≤
      (h+ε) + headFactor I P ε * ravg (fun i => r.work (seedRay c P i) F) := by
  apply (laser_fee v L f).trans
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  (suffices q0 : ∀ (i : NSA.Obj.El I), Scale.res G P ^ 2 * Scale.res G (hnatCast (hcard I)) * Rig.fee r (ieval (seedRay c P) i) F ≤ ε + headFactor I P ε * Rig.work r (ieval (seedRay c P) i) F from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2 _ qi3 _
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_ieval_const I (Ray I) (seedRay c P) q1) q3 :); have q5 := (Plot.app (@Rig.legal_fee G kx C I D X Z c r q1) q4 :);
        have q6 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q1 :); (Plot.app q5 q6 :)
      have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Rig.fee r (ieval
        (seedRay c P) i) F) q7
      let q9 := HDist.measure (HDist.unif I)
      have q10 := @HMeasure.slim_of_testable _ q9 (@Scale.Small.testable _ _ qi1)
      have q11 := @instModMassMeasure I G (HDist.unif I)
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => Rig.fee r (ieval (seedRay c P) i) F) q8
      have q13 := Sums.mul_left _ (Scale.res G P ^ 2 * Scale.res G (hnatCast (hcard I))) q12
      have q14 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q10) ε rfl
      have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (Plot.app (@legal_ieval_const I (Ray I) (seedRay c P) q15) q17 :); have q19 := (Plot.app
        (@Rig.legal_work G kx C I D X Z c r q15) q18 :); have q20 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) F q15 :); (Plot.app q19 q20 :)
      have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Rig.work r (ieval
        (seedRay c P) i) F) q21
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => Rig.work r (ieval (seedRay c P) i) F) q22
      have q24 := Sums.add _ q14 (Sums.mul_left _ (headFactor I P ε) q23)
      have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp I q9)
      have q26 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 q24 True.intro q0)); intro i
  let w := seedRay c P i
  unfold headFactor
  change _ ≤ ε + _ * F.d (r.spin w F)^2
  apply le_trans _ (absorb _ _ _ pe)
  rw [mul_assoc _ _ (F.d (r.spin w F)),mul_comm _ (F.d (r.spin w F))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (G.small_card_pos I).le)
  apply ((r.axis _).width_le F).trans
  refine mul_le_mul_of_nonneg_left ?_ (d_nonneg ..)
  have b : (r.warm w).norm ^ 2 ≤ G.res (initial P)^2 * G.res P :=
    L.warm_norm v.initial_room (v.pose i)
  change (r.warm w).norm + _ ≤ _
  linarith only [b,(norm_unit f).trans L.dim_x,sq_nonneg (F.norm-1/2),
    sq_nonneg ((r.warm w).norm-1/2)]

end OAI.NumberTheory.EllipticRank.SAM
