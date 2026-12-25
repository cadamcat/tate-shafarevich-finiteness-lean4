-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Fill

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

open HX.Obj Harp

include z in
omit [Regime z] in
theorem card_union : hcard (UnionObj I J) = hcard I + hcard J := by
  have i := z.G.small_hFinite I
  have j := z.G.small_hFinite J
  (suffices q0 : ∀ {I : Type}, Finite I → ∀ {J : Type}, Finite J → Nat.card (I ⊕ J) = Nat.card I + Nat.card J from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := @instAddHy._proof_1 ℕ instAddNat (hcard I) (hcard J)
      have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q30 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q28 := (fun (q7 : ShelfModel.Sample → Type)
        (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q27 := (fun
        (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) q12 (Rep.reidx q8 q10) :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (UnionObj I J)) _ q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q12 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q8 q10) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q7 (q10.run i))) q19 q21 :); have q23 := (Transfer.tr_eq _ _ (hcard (UnionObj I J)) _ _ _ q16
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q22) :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q6 (q10.run q24)) (q11 q24) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q23 q25) :) :);
        (Transfer.dischargeProof _ _ _ j _ q9 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q28 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
      exact Transfer.doneClose _ _ q33); rename_i qc1 qc0; clear I J qc1 qc0 card_union i j; intro I i J j)
  simp

theorem cell_budget (p : Job m) :
    (EjS 20).Mod (hcard (Menu.Cells p)) := by
  have i : (EjS 20).Small Page := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Hy ℝ) := hnatCast (EjN 19)
                                                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        let q6 := Ej 19
                                                        let q7 := Tropic.Step.one q5
                                                        have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 20) q7) (@Iff.refl _) q3
                                                        let q9 := Scale.v (EjS 20)
                                                        have q10 := Tropic.Step.cmp_link q5 q9 (Ej 20) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                        let q11 := Tropic.Step.cost q5 q6
                                                        let q12 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => Ej 20)
                                                          fun h => q2)) }
                                                        let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) q9
                                                        have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                        have q15 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                        have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 19 rfl)
                                                        have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q16
                                                        let q18 := Tropic.Step.two q5
                                                        have q19 := Tropic.Mag.weak q5 q12 q13 q18 q6 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q12 1 q6 9 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 9 2))
                                                          (Tropic.spot_intro q5 q12 2 q11 9 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q5 q13)
                                                        have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q15 _ q19)
                                                        have q21 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                        have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 9 rfl rfl) q17 q10 _ q20 q21
                                                        have q23 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 (Ej 20) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q7 9 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                                          (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 q13 _ q9 (Tropic.Mag.rootMark q5 q13))
                                                        have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 (Ej 20) 9 rfl rfl) q8 q10 _ q23
                                                          (@Tropic.checked q5 q12 _ 9 rfl rfl)
                                                        have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q7 9 rfl rfl)
                                                        have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q25) _ q15
                                                        let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                        have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                        let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30
                                                        have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q31
                                                        have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q29 q32
                                                        have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q6) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q6) q33
                                                        have q35 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@EjN_cast _))
                                                        have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                        let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30
                                                        have q39 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                          (⟨1, 0, 0⟩) q28) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q36 q29 q37
                                                        have q40 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q34 q35) q39
                                                        have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q43 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q38
                                                        have q44 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                          (⟨0, 1, 0⟩) q28) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q38 q29 q43
                                                        have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q54 := fun (q1 : ¬Scale.Mod (EjS 20) q2) => have q48 := (fun (q27 : ¬Tropic.Promo q5 true q2 q6) => have q42 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q2 _ q6 _
                                                          (Tropic.X.NF.atom q5 q6) q27) q41 :); have q46 := (Tropic.X.D.doneNeg q5 true q2 q38 q31 (Tropic.X.D.plus _ _ _ _ _ _ q42 q40 q44) (Tropic.X.NF.atom q5 q2) q45 :);
                                                          have q47 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 19)) q46 :); (Tropic.Step.cmp_z q5 q9 q2 q7 q1 q47 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _
                                                          (Classical.byContradiction q48) :); have q50 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q12 4 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 9 rfl rfl) q49
                                                          (Tropic.Step.cmp_z q5 q9 q2 q7 q1) (Tropic.Mag.twoMark q5 q13) :); have q51 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q19 _ q50) :);
                                                          have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 9 rfl rfl) q1 q10 _ q51
                                                          (@Tropic.checked q5 q12 _ 9 rfl rfl) :); have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q24) q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                        exact Classical.byContradiction q54))
  have j : (EjS 20).Small p.K := p.ok.columns_small.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 14) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                              have q6 := Tropic.Step.cmp_link q4 (Scale.v payScale) (Ej 14) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                              have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v payScale) fun h => Ej 20) }) 0
                                                                (Tropic.Step.one q4) 5 rfl rfl
                                                              have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v payScale) fun h => Ej 20) }) 1
                                                                (Scale.v payScale) 5 rfl rfl
                                                              have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 20)) (Ej 14))
                                                              have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v payScale) fun h => Ej 20) })
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                              have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 20 rfl)
                                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 14) (Ej 20) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                              have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                              have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v payScale) fun h => Ej 20) }) 2
                                                                (Ej 20) 5 rfl rfl
                                                              have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v payScale) fun h => Ej 20) })
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                              have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                              have q21 := fun (q1 : ¬payScale ≤ EjS 20) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v (EjS 20)) (Scale.v payScale) (Tropic.Step.one q4) q1 :);
                                                                have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 14)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                              exact Classical.byContradiction q21))
  exact Scale.small_mod _ _

theorem eyes_budget (p : Job m) : (EjS 20).Mod (hcard p.Eyes) := by
  have i : (EjS 20).Small Repeat := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 : (Hy ℝ) := hnatCast (EjN 20)
                                                          have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Ej 20
                                                          let q7 := Tropic.Step.one q5
                                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q3
                                                          let q9 := Scale.v (EjS 20)
                                                          have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                          let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q2) }
                                                          let q12 := Tropic.Mag.join q5 (Ej 0) q9
                                                          have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q12)
                                                          have q14 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q7 7 rfl rfl) (And.right (EjS_cmp 20))
                                                            (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                                          have q15 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                          have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 7 rfl rfl) q8 q10 _ q14 q15
                                                          let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                          have q19 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                          let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q20
                                                          have q22 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q21
                                                          have q23 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q19 q22
                                                          have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q6) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q6) q23
                                                          have q25 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@EjN_cast _))
                                                          have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q27 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                          let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q20
                                                          have q29 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q18) q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                            (⟨1, 0, 0⟩) q18) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q26 q19 q27
                                                          have q30 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q24 q25) q29
                                                          have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q28
                                                          have q34 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q18) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                                            (⟨0, 1, 0⟩) q18) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q28 q19 q33
                                                          have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q43 := fun (q1 : ¬Scale.Mod (EjS 20) q2) => have q38 := (fun (q17 : ¬Tropic.Promo q5 true q2 q6) => have q32 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q2 _ q6 _
                                                            (Tropic.X.NF.atom q5 q6) q17) q31 :); have q36 := (Tropic.X.D.doneNeg q5 true q2 q28 q21 (Tropic.X.D.plus _ _ _ _ _ _ q32 q30 q34) (Tropic.X.NF.atom q5 q2) q35 :);
                                                            have q37 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 20)) q36 :); (Tropic.Step.cmp_z q5 q9 q2 q7 q1 q37 :) :); have q39 := (Tropic.Step.promo_cmp _ _ _ _
                                                            (Classical.byContradiction q38) :); have q40 := (Tropic.Mag.weak q5 q11 q12 (Tropic.Step.two q5) q2 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q6
                                                            (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q11 1 q6 7 rfl rfl) q39 (Tropic.Step.cmp_z q5 q9 q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :);
                                                            have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q14 _ q40)
                                                            (@Tropic.checked q5 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q41) :)
                                                          exact Classical.byContradiction q43))
  have j : (EjS 20).Small p.guards := p.ok.guards_small.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 18 rfl)
                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                  have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 18) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                                  have q6 := Tropic.Step.cmp_link q4 (Scale.v (EjS 18)) (Ej 18) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                  have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v (EjS 18)) fun h => Ej 20) }) 0
                                                                    (Tropic.Step.one q4) 5 rfl rfl
                                                                  have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v (EjS 18)) fun h => Ej 20) }) 1
                                                                    (Scale.v (EjS 18)) 5 rfl rfl
                                                                  have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 20)) (Ej 18))
                                                                  have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v (EjS 18)) fun h => Ej 20) })
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                  have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 18) 20 rfl)
                                                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 18) (Ej 20) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                                  have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                    (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                                  have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v (EjS 18)) fun h => Ej 20) }) 2
                                                                    (Ej 20) 5 rfl rfl
                                                                  have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v (EjS 18)) fun h => Ej 20) })
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                                  have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                                  have q21 := fun (q1 : ¬EjS 18 ≤ EjS 20) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v (EjS 20)) (Scale.v (EjS 18)) (Tropic.Step.one q4) q1 :);
                                                                    have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 18)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                    have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                                  exact Classical.byContradiction q21))
  exact Scale.small_mod _ _

set_option maxHeartbeats 4000000 in
theorem remainder (n : ℕˢ) (hn : (EjS 20).Mod n) :
    ∃ R : NSA.Obj.{0}, z.G.Small R ∧
      (hcard R + n = EjN 21) ∧ tier z 21 / 2 ≤ z.G.res (hcard R) := by
  have h : n ≤ EjN 21 := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Ej 0
                             let q6 := Ej 20
                             let q7 := Tropic.Step.one q4
                             have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q7) (@Iff.refl _) q2
                             have q9 := Tropic.Step.cmp_link q4 (Scale.v (EjS 20)) q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                             let q10 := Ej 21
                             let q11 := Q 510000000
                             let q12 := Tropic.Step.cost q4 (Scale.v (EjS 20))
                             let q13 : (Hy ℝ) := hnatCast n
                             let q14 := Tropic.Op.sub q4 q5 q10
                             let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q6) (Tropic.fork q4 3 (fun h =>
                                                                q10) fun h => Tropic.Step.cost q4 q5))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q5) (Tropic.fork q4 6 (fun h => q11) fun h => q12)) (Tropic.fork q4 8 (fun h => Scale.v
                               (EjS 20)) (Tropic.fork q4 9 (fun h => q13) fun h => q14))) }
                             have q16 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q6) 11 rfl rfl
                             let q17 := Tropic.Mag.join q4 q5 q6
                             have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
                             let q19 := Tropic.Step.two q4
                             have q20 := Tropic.Mag.weak q4 q15 q17 q19 q6 (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q6 11 rfl rfl) (Tropic.Step.cost q4 q6) (Tropic.Pack.spot (Nat.pow 11 2)) q16
                               (Tropic.Step.cost_lb q4 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q17)
                             have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q16 q18) _ q20
                             have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl))) _ q21
                             have q23 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                             have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 11 rfl rfl) q8 q9 _ q22 q23
                             have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl)
                             have q26 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q5) 11 rfl rfl
                             have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
                             have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q25) _ (Tropic.Mag.marked _ _ _ _ _ q26 q27)
                             have q30 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q5 q11)) (Tropic.Op.eqSub q4 q5 q11) (And.left (And.right (Ej_trigger 0)))
                             let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q33
                             have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q34
                             have q36 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q32 q35
                             have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q11) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q11) q36
                             have q38 := Tropic.X.D.good _ _ q11 _ _ _ q37 (Tropic.Step.of_zero _ _ false q30)
                             have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q31
                             have q43 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q42
                             have q44 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q41 q43
                             have q48 := fun (q29 : ¬Tropic.Promo q4 true q11 q5) => have q39 := (Tropic.X.D.lack q4 q11 true q5 q34 (Tropic.X.NF.atom q4 q5) q29 :); have q45 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q39 q40) q38 q44 :); have q46 := (Tropic.X.D.doneNeg _ _ _ _ _ q45 (Tropic.X.NF.atom q4 q11) q32 :);
                               (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _)) q46 :)
                             have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                             have q52 := fun (q50 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.of_zero q4 q11 true q50)
                             have q53 := Tropic.Mag.weak q4 q15 q17 q19 q5 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) (Tropic.Step.cost q4 q5) (Tropic.Pack.spot (Nat.pow 11 4)) q26
                               (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_link _ q19 _ _ q49 q52) (Tropic.Mag.twoMark q4 q17)
                             have q54 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q4 q15 6 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) q49 q52 (Tropic.Mag.twoMark q4 q17)
                             let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q58
                             have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q63 : (Hy ℝ) := hnatCast (EjN 21)
                             have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q59
                             let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q63 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q68 q66
                             have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q13 q63) (Tropic.X.NF.atom q4 q13) (Tropic.X.NF.atom q4 q63) q69
                             have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q67)
                             have q74 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q72 q73
                             let q76 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q67
                             have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q78
                             have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q77 q79
                             have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q63 q10) (Tropic.X.NF.atom q4 q63) (Tropic.X.NF.atom q4 q10) q80
                             have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q63 q10) (@EjN_cast _))
                             have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q77 q35
                             have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q10) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q10) q83
                             have q85 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q5 q10) (@And.left _ _ (@Ej_trigger _))
                             have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q40 q77 q86
                             have q88 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q84 q85) q87
                             let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q76
                             have q90 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q42 q89
                             have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q44 q90
                             have q92 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q78 q42
                             have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q42
                             let q94 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q76
                             have q95 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q4) q42 q89 q94 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q42 q77 q93
                             have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q95 q92
                             have q97 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q81 q82) (Tropic.X.D.plus _ _ _ _ _ _ q88 q38 q91) q96
                             have q98 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q68 q43
                             have q103 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q25)
                             have q104 := Tropic.spot_intro q4 q15 8 (Scale.v (EjS 20)) 11 rfl rfl
                             have q106 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q25)
                             have q109 := fun (q107 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q107)
                             have q114 := fun (q105 : Tropic.Cmp q4 q19 q12 q7) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 7 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) q105 q109
                               (Tropic.Mag.twoMark q4 q5) :); have q111 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 7 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q106 _ q110) (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                               have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q111 :);
                               have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 11 rfl rfl) q8 q9 _ q112 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q113 :)
                             have q115 := Tropic.Mag.weak q4 q15 q17 q19 q12 (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q4 q15 7 q12 11 rfl rfl) (Scale.v (EjS 20)) (Tropic.Pack.spot (Nat.pow 11 8)) q104
                               (Tropic.Step.cost_ub _ _ q114) q109 (Tropic.Mag.twoMark q4 q17)
                             have q116 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q114) q109
                             have q117 := Tropic.Mag.weak _ _ _ _ _ _ q104 _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q116 q18
                             have q118 := Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q115 _ q117)
                             have q119 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 7 q12 11 rfl rfl) _ q118 (@Tropic.checked q4 q15 _ 11 rfl rfl)
                             have q121 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
                             have q122 := @Iff.mp _ (¬Tropic.Cmp q4 q6 q10 q7) (@Iff.refl _) q121
                             have q127 := fun (q125 : ¬Tropic.Good q4 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.sign_cover _ _ q125)
                             have q128 := Tropic.X.D.good _ _ q14 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q4 q11) (Classical.byContradiction q127)
                             have q129 := Tropic.X.D.good _ _ q14 _ _ _ q37 (Tropic.Step.of_zero _ _ false q30)
                             have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q131 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q130 q35
                             have q132 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q94 q34
                             let q133 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q34 q94
                             have q134 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q78 q133
                             have q135 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q132 q134
                             have q136 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q81 q82) (Tropic.X.D.plus _ _ _ _ _ _ q128 q129 q131) q135
                             have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q133
                             have q140 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) q78 q133 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q67) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q133 q68 q139
                             have q147 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))))) 11 rfl rfl
                             have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q89
                             have q154 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q33) q89 q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q89 q41 q153
                             have q159 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))))) 11 rfl rfl
                             have q162 := fun (q1 : ¬n ≤ EjN 21) => have q65 := (fun (q62 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q13 q63)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ n _) (@Tropic.Step.sign_cover q4 _ q62)) :);
                               have q71 := (Tropic.X.D.good _ _ q11 _ _ _ q70 (Classical.byContradiction q65) :); have q101 := (fun (q57 : ¬Tropic.Cmp q4 q19 q11 q13) => have q60 := (Tropic.X.D.small q4 true q11 true q13 q59
                               (Tropic.X.NF.atom q4 q13) q57 :); have q75 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q61) q71 q74 :); have q99 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q75 q97 q98)
                               (Tropic.X.NF.atom q4 q11) q32 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _)) q99 :) :);
                               have q102 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q52 :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 9 q13 11 rfl rfl) _ _
                               (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) hn q102 q119 :); have q150 := (fun (q56 : Tropic.Cmp q4 q19 q10 q14) => have q123 := (Tropic.Mag.weak q4 q15 q17 q19 q10 (Tropic.Pack.spot (Nat.pow 11 3))
                               (Tropic.spot_intro q4 q15 3 q10 11 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q4 q15 10 q14 11 rfl rfl) q56 (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q4 q17) :);
                               have q143 := (fun (q124 : ¬Tropic.Cmp q4 q19 q14 q13) => have q137 := (Tropic.X.D.small q4 true q14 true q13 q59 (Tropic.X.NF.atom q4 q13) q124 :); have q138 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q137 q61) (@Tropic.X.D.good q4 _ q14 _ _ _ q70 (Classical.byContradiction q65)) q74 :); have q141 := (Tropic.X.D.donePos _ _ _ _
                               (Tropic.X.D.plus _ _ _ _ _ _ q138 q136 q140) q84 :); (Tropic.Step.cmp_link _ _ _ _ q56 (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Step.sign_zero _ _ q141 q85) :) :);
                               have q144 := (Tropic.Step.cmp_link _ _ _ _ q56 (Tropic.Step.cmp_z _ _ _ _ q122) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 11 rfl rfl) _ _
                               (Tropic.spot_intro q4 q15 9 q13 11 rfl rfl) (Classical.byContradiction q143) q144 (Tropic.Mag.twoMark q4 q17) :); have q146 := (Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.plus _ _ _ _ q123 _ q145) :);
                               have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q10 11 rfl rfl) q122 q9 _ q146 q147 :); (Tropic.Mag.finish _ _
                               (Tropic.Mag.joinOut _ _ _ _ q24 q148) :) :); have q151 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q84 q150) q87 :); have q156 := (fun (q55 : ¬Tropic.Cmp q4 q19 q10 q11) =>
                               have q152 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.small q4 _ q10 _ q11 _ (Tropic.X.NF.atom q4 q11) q55) (@Tropic.X.D.good q4 _ q10 _ _ _ q37 q30) q131 :); have q155 := (Tropic.X.D.donePos _ _ _ _
                               (Tropic.X.D.plus _ _ _ _ _ _ q151 q152 q154) (Tropic.X.NF.atom q4 q10) :); (Tropic.Step.cmp_z _ _ _ _ q122 q155 :) :); have q157 := (Tropic.Mag.weak q4 q15 q17 q19 q10 (Tropic.Pack.spot (Nat.pow 11 3))
                               (Tropic.spot_intro q4 q15 3 q10 11 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q4 q15 6 q11 11 rfl rfl) (Classical.byContradiction q156) (Tropic.Step.cmp_z _ _ _ _ q122)
                               (Tropic.Mag.twoMark q4 q17) :); have q158 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q54 _ q157) :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q7 11 rfl rfl) _ _
                               (Tropic.spot_intro q4 q15 3 q10 11 rfl rfl) q122 q9 _ (Tropic.Mag.plus _ _ _ _ q28 _ q158) q159 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q160) :)
                             exact Classical.byContradiction q162)
  have e : EjN 21 - n + n = EjN 21 := by
    (suffices q0 : ∀ (n capture : ℕ), n ≤ capture → capture - n + n = capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := EjN 21
        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :);
          have q20 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q2 (q10.run i) ≤ q4 (q10.run i)) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q6 n) _
          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ q6 q4 q5 q10)) (@Rep.reidx q1 _ _ n q2 q3 q10)) :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q6 - n) _ (fun i => q4 (q10.run i) - q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ n _ (fun i => q2 (q10.run i)) q13 (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (q6 - n) n) _ q14 :); have q16 := (Transfer.tr_eq _ _ _ _ _ _ q15
          (Rep.reidx q5 q10) :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _ (q11 q17) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ h _ q9 q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
        exact Transfer.doneClose _ _ q25); clear n hn h; intro n capture h)
    exact Nat.sub_add_cancel h
  have g : ((EjN 21 - n : ℕˢ) : ℝˢ) + n = EjN 21 := by exact_mod_cast e
  refine ⟨HFin (EjN 21 - n), Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 : (Hy ℝ) := hnatCast (EjN 21 - n)
                                                   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Ej 20
                                                   let q7 := Tropic.Step.one q5
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q3
                                                   have q9 := Tropic.Step.cmp_link q5 (Scale.v (EjS 20)) q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   let q10 := Ej 21
                                                   let q11 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) q10) (Scale.v z.G)
                                                   have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q11)
                                                   have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                   let q14 := Tropic.Step.cost q5 q10
                                                   let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4
                                                     (Tropic.fork q5 3 (fun h => q10) fun h => q14) (Tropic.fork q5 5 (fun h => Ej 50) fun h => q2)) }
                                                   have q16 := Tropic.spot_intro q5 q15 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                   let q17 := Tropic.Step.two q5
                                                   have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q11)
                                                   have q19 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q16 q13) _ q18
                                                   have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _ q19
                                                   have q21 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                   have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) q8 q9 _ q20 q21
                                                   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl)
                                                   have q24 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q14 9 rfl rfl) (@Tropic.Mag.rightMark q5 q11 _ q10 q12)
                                                   have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
                                                   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q10 q7) (@Iff.refl _) q25
                                                   have q27 := Tropic.Mag.weak q5 q15 q11 q17 q10 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q15 3 q10 9 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 9 4))
                                                     (Tropic.spot_intro q5 q15 4 q14 9 rfl rfl) (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q5 q11)
                                                   have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) _ (Tropic.Mag.plus _ _ _ _ q24 _ q27)
                                                   have q29 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q10 9 rfl rfl) q26 q9 _ q28 q29
                                                   have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
                                                   have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Ej 50) q7) (@Iff.refl _) q31
                                                   have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                     (@Tropic.Mag.rightMark q5 q11 _ _ (Tropic.Mag.rootMark q5 q11))
                                                   have q34 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                                   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 (Ej 50) 9 rfl rfl) q32 q9 _ q33 q34
                                                   have q36 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q30) q35
                                                   have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) _ q24
                                                   let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39
                                                   have q41 := Tropic.X.D.good q5 true q2 false (hnatCast n) q40 (Tropic.X.NF.atom q5 (hnatCast n)) (trop_hnatCast n)
                                                   let q42 : (Hy ℝ) := hnatCast (EjN 21)
                                                   let q43 := q2 + hnatCast n
                                                   let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q44
                                                   have q46 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q45 q40
                                                   let q47 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q45 q40
                                                   have q48 := Tropic.X.NF.add q5 q2 (hnatCast n) q43 q45 q40 q47 (@Eq.refl (Hy ℝ) q43) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (hnatCast n)) q46
                                                   have q49 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q47
                                                   let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q42 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q51 q49
                                                   have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q43 q42) q48 (Tropic.X.NF.atom q5 q42) q52
                                                   have q54 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q43 q42) g)
                                                   have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q44
                                                   have q59 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q45 q40 q58 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q39) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q56 q57 q55
                                                   have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q59 q51 q55
                                                   have q61 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q53 q54) q60
                                                   have q62 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q58
                                                   have q63 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q58 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q39) q40 (@Cash.Proof.z (Hy ℝ)
                                                     (Tropic.X.NF.setup q5)) q58 q57 q62
                                                   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q50
                                                   have q65 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q58 q64
                                                   have q66 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q63 q65
                                                   let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                   have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q64
                                                   let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q67
                                                   let q71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q67
                                                   have q72 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q70 q64 q71 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q64 q68 q69
                                                   have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q42 q10) (Tropic.X.NF.atom q5 q42) (Tropic.X.NF.atom q5 q10) q72
                                                   have q74 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q42 q10)) (Tropic.Op.eqSub q5 q42 q10) (EjN_cast 21)
                                                   have q75 := Tropic.X.D.good _ _ q2 _ _ _ q73 (Tropic.Step.of_zero _ _ true q74)
                                                   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q50
                                                   have q78 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q70 q64 q71 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                                                     (Tropic.X.NF.setup q5)) q68 q76 q55
                                                   have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q77
                                                   have q80 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q71 q77 q70 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q77 q68 q79
                                                   have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q84 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q76 q62
                                                   have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q95 := fun (q1 : ¬Scale.Mod z.G q2) => have q89 := (fun (q38 : ¬Tropic.Promo q5 true q2 q10) => have q81 := (Tropic.X.D.lack q5 q2 true q10 q71 (Tropic.X.NF.atom q5 q10) q38 :);
                                                     have q83 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q81 q82) (Tropic.X.D.negate _ _ _ _ _ q75 q78) q80 :); have q85 := (Tropic.X.D.plus q5 true q2 (@Cash.Proof.node
                                                     (Hy ℝ) (Tropic.X.NF.setup q5) q58 q64) q77 q58 (Tropic.X.D.plus _ _ _ _ _ _ q41 q61 q66) q83 q84 :); have q87 := (Tropic.X.D.doneNeg q5 true q2 q58 q45 q85
                                                     (Tropic.X.NF.atom q5 q2) q86 :); have q88 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 21 - n)) q87 :); (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1 q88 :) :);
                                                     have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :); have q91 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q15 3 q10 9 rfl rfl) q90 (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1) (Tropic.Mag.twoMark q5 q11) :); have q92 := (Tropic.Mag.plus _ _ _ _ q37 _
                                                     (Tropic.Mag.plus _ _ _ _ q27 _ q91) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q1 q9 _ q92
                                                     (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q93) :)
                                                   exact Classical.byContradiction q95)), ?_, ?_⟩
  · simpa using e
  · rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 := tier z 21 / 2
                      let q4 : (Hy ℝ) := hnatCast (EjN 21 - n)
                      let q5 := Scale.res z.G q4
                      have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                      let q9 := Ej 0
                      let q10 := Ej 20
                      let q11 := Tropic.Step.one q8
                      have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) q6
                      let q13 := Scale.v (EjS 20)
                      have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                      let q15 := Tropic.Mag.join q8 q9 q10
                      let q16 := Ej 21
                      let q17 := Scale.v z.G
                      let q18 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q16) q17
                      have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q18)
                      have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                      let q21 := Tropic.Step.cost q8 q16
                      let q22 := Scale.R.val (Scale.res z.G q16)
                      let q23 := q16 - q22
                      let q24 := Q 510000000
                      let q25 := Tropic.Step.cost q8 q24
                      let q26 := Tropic.Step.cost q8 q13
                      let q27 : (Hy ℝ) := hnatCast n
                      let q28 := Scale.R.val q5
                      let q29 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tier z 21)) (@Scale.R.val z.G 2)
                      let q30 := Tropic.Op.sub q8 q29 q28
                      let q31 := q4 - q28
                      let q32 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q10) fun h =>
                                                         q16)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q21) fun h => Ej 50) (Tropic.fork q8 6 (fun h => q23) fun h => q25))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8
                        (fun h => q24) fun h => q26) (Tropic.fork q8 10 (fun h => q13) fun h => q27)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q28) fun h => q30) (Tropic.fork q8 14 (fun h => q31) (Tropic.fork q8 15 (fun h => q4)
                        fun h => q22)))) }
                      have q33 := Tropic.spot_intro q8 q32 2 (Tropic.Step.cost q8 q10) 13 rfl rfl
                      let q34 := Tropic.Step.two q8
                      have q35 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8 q18)
                      have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q33 q20) _ q35
                      have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q11 13 rfl rfl))) _ q36
                      have q38 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                      have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) q12 q14 _ q37 q38
                      have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl)
                      have q41 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q32 4 q21 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q19)
                      have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
                      have q43 := @Iff.mp _ (¬Tropic.Cmp q8 q10 q16 q11) (@Iff.refl _) q42
                      have q44 := Tropic.Mag.weak q8 q32 q18 q34 q16 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q8 q32 4 q21 13 rfl rfl)
                        (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18)
                      have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q40) _ (Tropic.Mag.plus _ _ _ _ q41 _ q44)
                      have q46 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                      have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ q45 q46
                      have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
                      have q49 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Ej 50) q11) (@Iff.refl _) q48
                      have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 5 (Ej 50) 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q49)
                        (@Tropic.Mag.rightMark q8 q18 _ q17 (Tropic.Mag.rootMark q8 q18))
                      have q51 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) 13 rfl rfl
                      have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 5 (Ej 50) 13 rfl rfl) q49 q14 _ q50 q51
                      have q53 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q52
                      have q56 := fun (q54 : ¬Tropic.Cmp q8 q17 q16 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q8 q18 _ q17 q53 (@Tropic.Mag.forceOut q8 q32 q18 q17 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q54 q14 _ q45 q46))
                      have q57 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q16) (Classical.byContradiction q56)
                      have q58 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q11 q23) (@Iff.refl _) q57
                      have q64 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q16)) rfl
                      have q66 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q18)
                      let q72 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q72
                      have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q76 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q76
                      have q78 := Tropic.X.D.good q8 true q4 false q27 q77 (Tropic.X.NF.atom q8 q27) (trop_hnatCast n)
                      let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q72
                      have q80 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q79 q77
                      let q82 : (Hy ℝ) := hnatCast (EjN 21)
                      let q83 := q4 + q27
                      let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q84
                      have q86 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q85 q77
                      have q87 := Tropic.X.NF.add q8 q4 q27 q83 q85 q77 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q85 q77) (@Eq.refl (Hy ℝ) q83) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q27) q86
                      have q88 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q85
                      let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q82 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q90 q88
                      have q92 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q91 q86
                      have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q83 q82) q87 (Tropic.X.NF.atom q8 q82) q92
                      have q94 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q83 q82) g)
                      have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                      have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q89
                      let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q84
                      let q100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q89
                      have q101 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q85 q98 q99 q100 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q8)) q97 q90 q96
                      have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q101 q95 q96
                      have q103 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q93 q94) q102
                      have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q105 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      let q106 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q105
                      have q107 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q106
                      have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q104 q107
                      have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q22) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q22) q108
                      let q110 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q106 q79
                      have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q111 q104 q96
                      have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q100
                      let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q105
                      have q117 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q116 q100 q106 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q100 q114 q115
                      have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q82 q16) (Tropic.X.NF.atom q8 q82) (Tropic.X.NF.atom q8 q16) q117
                      have q119 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q82 q16) (@EjN_cast _))
                      have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q121 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q116 q100 q106 q98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q8)) q114 q120 q96
                      have q122 := Tropic.X.D.negate q8 true q4 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q116 q100) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q106 q98) (Tropic.X.D.good _ _ q4 _ _ _ q118 q119) q121
                      have q123 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q73 q98
                      have q124 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q98 q73)
                      have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q114 q123 q124
                      have q126 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q99
                      have q127 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q99 q100 q98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q99 q120 q126
                      have q128 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q76) q73
                      let q129 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q76) q73
                      have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q99 q129
                      have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q127 q128 q130
                      have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q95 q104 q96
                      have q134 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q99 q129 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q77 q79) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q99 q133 q126
                      have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q143 := fun (q61 : ¬Tropic.Cmp q8 q17 q4 q11) => have q71 := (fun (q63 : Tropic.Promo q8 true q4 q22) => have q65 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q63)
                        (Tropic.Step.cmp_z _ _ _ _ q61) :); have q67 := (Tropic.Mag.weak q8 q32 q18 q17 q22 (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.spot_intro q8 q32 16 q22 13 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 13 0))
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q64 q65 q66 :); have q68 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 16 q22 13 rfl rfl)
                        (Tropic.Step.promo_cmp _ _ _ _ q63) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q8 q18) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q61 q14 _ (Tropic.Mag.plus _ _ _ _ q67 _ q68) (@Tropic.checked q8 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q69) :) :);
                        have q74 := (Tropic.X.D.lack q8 q4 true q22 q73 (Tropic.X.NF.atom q8 q22) q71 :); have q81 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q74 q75) q78 q80 :); have q138 := (fun
                        (q62 : ¬Tropic.Promo q8 true q4 q23) => have q113 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q4 true q23 q110 q109 q62) q112 :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _ q103
                        (Tropic.X.D.plus _ _ _ _ _ _ q113 q122 q125) q131 :); have q136 := (Tropic.X.D.doneNeg q8 true q4 q99 q85 (Tropic.X.D.plus _ _ _ _ _ _ q81 q132 q134) (Tropic.X.NF.atom q8 q4) q135 :);
                        have q137 := (Tropic.Step.sign_zero q8 q4 (trop_hnatCast (EjN 21 - n)) q136 :); (Tropic.Step.cmp_z _ _ _ _ q61 q137 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :);
                        have q140 := (Tropic.Step.cmp_link _ q34 _ _ q139 (Tropic.Step.cmp_z _ _ _ _ q61) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 q140 _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.strong q8 q32 q18 q17 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q4 _
                        (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q61 q14) _ (@Tropic.Mag.weak q8 q32 q18 q34 q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) q139
                        (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q8 q18))) (@Tropic.checked q8 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q141) :)
                      have q144 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q4) (Classical.byContradiction q143)
                      have q145 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q11 q31) (@Iff.refl _) q144
                      have q147 := Tropic.Op.flipMul q8 q22 (Tropic.Op.inv q8 2) q29 (Tropic.Op.divRow q8 q22 2)
                      have q148 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                      have q149 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q72
                      have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q149 rfl
                      let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q72
                      have q152 := Tropic.X.NF.scale q8 q22 q29 q73 q151 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q147 q148) (Tropic.X.NF.atom q8 q22) q150
                      have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q151
                      let q154 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q156 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q155 q153
                      have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q29 q28) q152 (Tropic.X.NF.atom q8 q28) q156
                      have q162 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q154
                      have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q162 rfl
                      have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q149 rfl
                      let q165 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q154
                      have q166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q165 q73
                      have q167 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q163 q164 q166
                      let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q154
                      have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q162 rfl
                      have q177 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q15)
                      have q178 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q8 q15)
                      have q179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q33 q177) _ q178
                      have q180 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q40) _ q179
                      have q181 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) q12 q14 _ q180 q38
                      have q184 := fun (q182 : Tropic.Good q8 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q8 true true q24) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q24) (@And.left _ _ (@Q_large _))
                        (Tropic.Step.of_zero q8 q24 true q182)
                      have q186 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q40)
                      have q188 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q40)
                      have q191 := fun (q189 : Tropic.Good q8 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q189)
                      have q196 := fun (q187 : Tropic.Cmp q8 q34 q26 q11) => have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 9 q26 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q187 q191
                        (Tropic.Mag.twoMark q8 q9) :); have q193 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q32 9 q26 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q188 _ q192) (@Tropic.checked q8 q32 _ 13 rfl rfl) :);
                        have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q193 :);
                        have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 1 q10 13 rfl rfl) q12 q14 _ q194 (@Tropic.checked q8 q32 _ 13 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q195 :)
                      have q197 := Tropic.Mag.weak q8 q32 q15 q34 q26 (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.spot_intro q8 q32 9 q26 13 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.spot_intro q8 q32 10 q13 13 rfl rfl)
                        (Tropic.Step.cost_ub _ _ q196) q191 (Tropic.Mag.twoMark q8 q15)
                      have q198 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q196) q191
                      have q199 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 10 q13 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q198 q177
                      have q200 := Tropic.Mag.plus _ _ _ _ q186 _ (Tropic.Mag.plus _ _ _ _ q197 _ q199)
                      have q201 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q32 9 q26 13 rfl rfl) _ q200 (@Tropic.checked q8 q32 _ 13 rfl rfl)
                      have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q162 rfl
                      have q213 := fun (q211 : Tropic.Cmp q8 q34 q16 q23) => have q212 := (Tropic.Mag.joinOut _ _ _ _ q53 (@Tropic.Mag.forceOut q8 q32 q18 q17 q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) q11 _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 (@Tropic.Step.cmp_link q8 q34 q16 q23 q211 (Tropic.Step.cmp_z _ _ _ _ q43)) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.strong q8 q32 q18 q10 q11 _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14) _ (@Tropic.Mag.weak q8 q32 q18 q34 q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q23 _
                        (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) q211 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18))) (@Tropic.checked q8 q32 _ 13 rfl rfl)) :); (Tropic.Mag.finish _ _ q212 :)
                      have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q165 q106
                      let q216 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q165 q106
                      have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q216
                      have q218 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q215 q75 q217
                      have q220 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q221 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q106
                      let q222 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q154
                      have q223 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q165 q106 q222 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q106 q220 q221
                      let q229 := Scale.R.val q3
                      have q238 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q76
                      have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q238 rfl
                      have q240 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q83 q82) g)
                      have q241 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q238 rfl
                      have q242 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q84
                      have q243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q242 (@Eq.refl Bool true)
                      have q244 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q89
                      have q245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q244 (@Eq.refl Bool true)
                      let q246 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q84
                      let q247 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q89
                      have q248 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q246 q247
                      have q249 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q243 q245 q248
                      let q250 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q246 q247
                      let q251 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q76
                      have q252 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q250 q251
                      have q253 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q249 q241 q252
                      have q254 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q93 q240) q253
                      have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q76 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q256 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q250
                      let q257 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q76
                      have q258 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q250 q251 q257 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q250 q255 q256
                      let q260 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q154
                      have q261 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q260 q250
                      have q268 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q105
                      have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q268 rfl
                      have q270 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q149 rfl
                      let q271 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q105
                      let q272 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q72
                      have q273 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q271 q272
                      have q274 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q269 q270 q273
                      have q276 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q85
                      have q277 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q155 q276
                      have q278 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q28) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q28) q277
                      let q279 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q154
                      let q280 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q279 q85
                      have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q162 rfl
                      have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q242 rfl
                      let q283 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q84
                      have q284 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q260 q283
                      have q285 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q281 q282 q284
                      have q287 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q82 q16) (@EjN_cast _))
                      have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q268 rfl
                      have q289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q244 rfl
                      let q290 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q105
                      let q291 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q89
                      have q292 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q290 q291
                      have q293 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q288 q289 q292
                      have q294 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q118 q287) q293
                      have q295 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q260 q290
                      have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q283 q291
                      let q297 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q283 q291
                      have q298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q260 q290) q297
                      have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q295 q296 q298
                      have q300 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q105 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q301 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q260
                      have q302 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q260 q290 q271 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q260 q300 q301
                      have q303 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q272 q297
                      let q304 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q297 q272
                      have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q260 q304
                      have q306 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q302 q303 q305
                      have q308 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                      have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q84 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q310 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q89 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q311 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q246 q247 q283 q291 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                        (Tropic.X.NF.setup q8)) q309 q310 q96
                      have q312 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q272
                      have q313 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q297 q272 q250 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q272 q311 q312
                      have q314 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q173 q272
                      let q315 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q272
                      have q316 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q260 q250 q260 q304 q173 q272 q315 q308 q313 q314
                      have q317 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q318 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q319 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q317 q318 q96
                      have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q329 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q85 q98
                      have q330 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q329
                      have q331 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q328 q330
                      have q333 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q73 q329
                      let q334 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q329 q73
                      have q335 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q165 q334
                      have q336 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q333 q335
                      have q340 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q40)
                      have q341 := Tropic.Mag.scaleLB _ _ q18 _ _ (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl)
                      have q343 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q40)
                      have q346 := fun (q344 : Tropic.Good q8 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q344)
                      have q350 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl) (Tropic.Step.cost_lb q8 q24) q184 (Tropic.Mag.rootMark q8 q34)
                      have q352 := @Iff.mp _ (¬Tropic.Cmp q8 q34 q24 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                      have q353 := Tropic.checked q8 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))))) 13 rfl rfl
                      have q355 := fun (q342 : Tropic.Cmp q8 q34 q25 q11) => have q347 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q342 q346
                        (Tropic.Mag.rootMark q8 q34) :); have q348 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q343 _ q347) (@Tropic.checked q8 q32 _ 13 rfl
                        (@Eq.refl Bool true)) :); have q349 := (Tropic.Mag.marked q8 q32 q34 q24 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl) q348 :); have q351 := (Tropic.Mag.plus _ _ _ _
                        (Tropic.Mag.ofUnit _ _ q34 _ q40) _ (Tropic.Mag.plus _ _ _ _ q349 _ q350) :); have q354 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q352 q14 _ q351 q353 :); (Tropic.Mag.finish _ _ q354 :)
                      have q356 := Tropic.Mag.weak q8 q32 q18 q34 q25 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q8 q32 7 q25 13 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl)
                        (Tropic.Step.cost_ub _ _ q355) q346 (Tropic.Mag.twoMark q8 q18)
                      have q362 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q155 q97 q96
                      have q364 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q173 q116
                      have q365 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q99 q100
                      let q366 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q99 q100
                      have q367 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q116) q366
                      have q368 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q364 q365 q367
                      have q370 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q173
                      have q371 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q111 q370
                      have q372 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q79 q366
                      let q373 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q366 q79
                      have q374 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q173 q373
                      have q375 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q371 q372 q374
                      have q377 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q378 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q101 q75 q96
                      have q379 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q279
                      have q380 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q165 q334 q173 q373 q279 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q279 q377 q378 q379
                      have q391 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q162 rfl
                      have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q162 rfl
                      have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q242 rfl
                      let q427 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q84
                      have q428 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q222 q427
                      have q429 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q425 q426 q428
                      have q431 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q222 q116
                      have q432 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q427 q100
                      let q433 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q427 q100
                      have q434 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q222 q116) q433
                      have q435 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q431 q432 q434
                      have q437 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q222
                      have q438 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q222 q116 q106 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q222 q111 q437
                      have q439 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q79 q433
                      let q440 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q433 q79
                      have q441 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q222 q440
                      have q442 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q438 q439 q441
                      have q444 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q154 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q445 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q84 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q446 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q85 q98 q427 q100 q99 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q99 q445 q90 q126
                      have q447 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q329 q73 q433 q79 q99 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q99 q446 q75 q126
                      have q448 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q99
                      have q449 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q165 q334 q222 q440 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q99 q99 q444 q447 q448
                      have q459 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q97 q370
                      have q475 := Tropic.X.D.good q8 true q30 false q4 q85 (Tropic.X.NF.atom q8 q4) (trop_hnatCast (EjN 21 - n))
                      have q476 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q84 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                      have q477 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q85 q247
                      let q478 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q85 q247
                      have q479 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q246 q247 q246 q85 q478 q476 q477
                      have q480 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q478 q251
                      have q481 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q479 q480
                      have q482 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q475 q243) q254 q481
                      have q483 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q478
                      have q484 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q478 q251 q257 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q478 q255 q483
                      have q494 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q173 q290
                      have q495 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q99 q291
                      let q496 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q99 q291
                      have q497 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q290) q496
                      have q498 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q494 q495 q497
                      have q499 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q300 q370
                      have q500 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q272 q496
                      let q501 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q496 q272
                      have q502 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q173 q501
                      have q503 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q499 q500 q502
                      have q505 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q97 q310 q96
                      have q506 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q496 q272 q478 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q272 q505 q312
                      have q507 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q173 q501 q478 q272 q315 q506 q314
                      have q516 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q149 rfl
                      have q517 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q222 q79
                      let q518 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q222 q79
                      have q519 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q8) q279 q151 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) q222 q79 q518 q425 q516 q517
                      have q521 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q79
                      have q522 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q222 q79 q165 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q79 q444 q521
                      let q524 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                      have q525 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q524)
                      have q526 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q114 q525
                      have q527 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q16) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q16) q526
                      have q528 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 q16)) (Tropic.Op.leSub q8 q9 q16) (@And.left _ _ (@Ej_trigger _))
                      have q529 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q524 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q530 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q114 q529 q96
                      have q531 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q527 q528) q530
                      have q532 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q9 q24)) (Tropic.Op.eqSub q8 q9 q24) (And.left (And.right (Ej_trigger 0)))
                      have q533 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q534 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q533 q525
                      have q535 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q24) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q24) q534
                      have q536 := Tropic.X.D.good _ _ q24 _ _ _ q535 (Tropic.Step.of_zero _ _ false q532)
                      have q537 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q524 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q538 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q537 q107
                      let q539 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                      have q540 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q539 q106
                      have q541 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q538 q540
                      have q543 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q539
                      have q544 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q539 q106 q116 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q539 q114 q543
                      have q545 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q539 q73
                      let q546 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q539 q73
                      have q547 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q116 q73 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q539 q106) q539 q546 q544 q545
                      have q549 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q104 q543
                      have q557 := fun (q1 : ¬q3 ≤ q5) => have q160 := (fun (q158 : ¬Tropic.Good q8 true false q30) => q1 (@Iff.mpr _ _ (@RTrop.le _ q3 q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q29 q28)
                        (@Tropic.Step.sign_cover q8 q30 q158))) :); have q161 := (Tropic.X.D.good _ _ q28 _ _ _ q157 (Classical.byContradiction q160) :); have q231 := (fun (q228 : Tropic.Good q8 false false q30) => have q230 := (@Iff.mpr
                        (q229 ≤ q28) (Tropic.Good q8 true true q30) (Tropic.Op.leSub q8 q29 q28) (Tropic.Step.of_zero _ _ true q228) :); (q1 (Iff.mpr (@RTrop.le z.G q3 q5) q230) :) :); have q389 := (fun
                        (q60 : Tropic.Promo q8 true q24 q28) => have q172 := (fun (q170 : ¬Tropic.Good q8 true false q28) => Tropic.Step.promo_sign _ _ _ _ q60 (Tropic.Step.sign_cover _ _ q170) :);
                        have q174 := (Tropic.X.D.good _ _ q30 _ _ q173 (Tropic.X.NF.atom q8 q28) (Classical.byContradiction q172) :); have q185 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) q184 :);
                        have q326 := (fun (q168 : Tropic.Cmp q8 q34 q28 q27) => have q202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) hn
                        (Tropic.Step.cmp_link _ _ _ _ q168 q185) q201 :); have q208 := (fun (q204 : Tropic.Cmp q8 q34 q16 q28) => have q205 := (Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q8 q32 q15 _
                        (@Tropic.Mag.weak q8 q32 q15 q34 q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q27 _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) q168 q185 (Tropic.Mag.twoMark q8 q15)) _ (@Tropic.Mag.weak q8 q32 q15 q34 q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q204 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q15))) :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ q205 (@Tropic.checked q8 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
                        (Tropic.Mag.joinOut _ _ _ _ q181 q206) :) :); have q209 := (Tropic.X.D.small q8 false q16 false q28 q173 (Tropic.X.NF.atom q8 q28) q208 :); have q226 := (fun (q203 : ¬Tropic.Cmp q8 q34 q16 q30) =>
                        have q214 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q157 q203) q167 :); have q219 := (Tropic.X.D.plus _ _ _ _ _ _ q214 (Tropic.X.D.small _ false _ false _ _ q109 q213) q218 :);
                        have q224 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q209 q210) q219 q223 :); have q225 := (Tropic.X.D.donePos _ _ _ _ q224 (Tropic.X.NF.atom q8 q16) :);
                        (Tropic.Step.cmp_z _ _ _ _ q43 q225 :) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) (Classical.byContradiction q226)
                        (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q15) :); have q236 := (fun (q176 : Tropic.Cmp q8 q34 q30 q27) => have q232 := (Tropic.Mag.weak q8 q32 q15 q34 q30 (Tropic.Pack.spot (Nat.pow 13 13))
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) q176 q231 (Tropic.Mag.twoMark q8 q15) :); have q233 := (Tropic.Mag.plus _ _ _ _ q202 _
                        (Tropic.Mag.plus _ _ _ _ q227 _ q232) :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ q233
                        (@Tropic.checked q8 q32 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q234) :) :); have q237 := (Tropic.X.D.small q8 true q30 true q27 q77 (Tropic.X.NF.atom q8 q27) q236 :);
                        have q259 := (Tropic.X.D.plus q8 true q30 q257 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q250 q251) q250 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q237 q239) q254 q258 :); have q262 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q174 q175) q259 q261 :); have q267 := (fun (q263 : Tropic.Promo q8 false q30 q23) => have q264 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q263) q231 :);
                        have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 q264 _ (@Tropic.Mag.plus q8 q32 q18 _
                        (@Tropic.Mag.strong q8 q32 q18 q10 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) (Classical.byContradiction q226) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18)) _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q30 _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q263) q231 (Tropic.Mag.twoMark q8 q18))))
                        (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q265) :) :); have q275 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                        (Tropic.X.D.lack _ _ _ _ _ q109 q267) q274 :); have q322 := (fun (q169 : ¬Tropic.Promo q8 true q30 q31) => have q286 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q8 q30 true q31 q280 q278 q169) q285 :);
                        have q307 := (Tropic.X.D.plus _ _ _ _ _ _ q275 (Tropic.X.D.plus _ _ _ _ _ _ q286 q294 q299) q306 :); have q320 := (Tropic.X.D.doneNeg q8 true q30 q315 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q279 q151)
                        (Tropic.X.D.plus _ _ _ _ _ _ q262 q307 q316) q157 q319 :); have q321 := (@Iff.mpr (q229 ≤ q28) (Tropic.Good q8 true true q30) (Tropic.Op.leSub q8 q29 q28) q320 :); (q1 (Iff.mpr (@RTrop.le z.G q3 q5) q321) :) :);
                        have q323 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q322) :); have q324 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q145 (Tropic.Step.cmp_link _ q34 _ _ q323 q231) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.strong q8 q32 q18 q10 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) (Classical.byContradiction q226) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q31 _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) q323 q231 (Tropic.Mag.twoMark q8 q18)))) (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q324) :) :); have q327 := (Tropic.X.D.small q8 true q28 true q27 q77 (Tropic.X.NF.atom q8 q27) q326 :); have q332 := (Tropic.X.D.plus _ _ _ _ _ _
                        (Tropic.X.D.negate _ _ _ _ _ q327 q95) (Tropic.X.D.good _ _ q28 _ _ _ q93 q240) q331 :); have q337 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q161 q167) q332 q336 :); have q361 := (fun
                        (q338 : Tropic.Promo q8 false q28 q23) => have q339 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q338) q185 :); have q357 := (Tropic.Mag.plus _ _ _ _ q356 _ (@Tropic.Mag.plus q8 q32 q18 _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q184 (Tropic.Mag.twoMark q8 q18)) _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q338) q185 (Tropic.Mag.twoMark q8 q18))) :);
                        have q358 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _ q357 :); have q359 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 q339 _ q358 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q359) :) :); have q383 := (fun
                        (q146 : ¬Tropic.Promo q8 true q28 q31) => have q363 := (Tropic.X.D.negate q8 true q28 q280 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q99) (Tropic.X.D.lack _ _ _ _ _ q278 q146) q362 :);
                        have q369 := (Tropic.X.D.plus _ _ _ _ _ _ q363 (Tropic.X.D.good _ _ q28 _ _ _ q118 q287) q368 :); have q376 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q109 q361) q369 q375 :);
                        have q381 := (Tropic.X.D.plus q8 true q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q165 q334) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q373) q279 q337 q376 q380 :);
                        have q382 := (Tropic.X.D.doneNeg _ _ _ _ _ q381 (Tropic.X.NF.atom q8 q28) q155 :); (Tropic.Step.promo_sign _ _ _ _ q60 q382 :) :); have q384 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q383) :);
                        have q385 := (Tropic.Mag.plus _ _ _ _ q356 _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl)
                        (Tropic.Step.promo_cmp _ _ _ _ q60) q184 (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q28 _ (@Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q31 _
                        (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) q384 q185 (Tropic.Mag.twoMark q8 q18))) :); have q386 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _ q385 :);
                        have q387 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q145 (Tropic.Step.cmp_link _ q34 _ _ q384 q185) _ q386
                        (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q387) :) :); have q390 := (Tropic.X.D.lack q8 q24 true q28 q173 (Tropic.X.NF.atom q8 q28) q389 :);
                        have q515 := (fun (q392 : Tropic.Cmp q8 q34 q24 q30) => have q473 := (fun (q394 : Tropic.Cmp q8 q34 q30 q27) => have q395 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) hn (Tropic.Step.cmp_link _ _ _ _ q394 q231) q201 :); have q403 := (fun (q400 : Tropic.Cmp q8 q34 q16 q30) => have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ (@Tropic.Mag.plus q8 q32 q15 _ q395 _ (@Tropic.Mag.plus q8 q32 q15 _ (@Tropic.Mag.weak q8 q32 q15 q34 q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q400 (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q15)) _ (@Tropic.Mag.weak q8 q32 q15 q34 q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q27 _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) q394 q231 (Tropic.Mag.twoMark q8 q15)))) (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q401) :) :); have q404 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q157 q403) q167 :);
                        have q405 := (Tropic.X.D.plus _ _ _ _ _ _ q404 (Tropic.X.D.small _ false _ false _ _ q109 q213) q218 :); have q408 := (fun (q398 : ¬Tropic.Cmp q8 q34 q16 q28) =>
                        have q399 := (Tropic.X.D.small q8 false q16 false q28 q173 (Tropic.X.NF.atom q8 q28) q398 :); have q406 := (Tropic.X.D.plus q8 false q16 q222 q216 q106 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q399 q210) q405 q223 :);
                        have q407 := (Tropic.X.D.donePos _ _ _ _ q406 (Tropic.X.NF.atom q8 q16) :); (Tropic.Step.cmp_z _ _ _ _ q43 q407 :) :); have q411 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q408)
                        (Tropic.Step.cmp_z _ _ _ _ q43) :); have q457 := (fun (q409 : Tropic.Cmp q8 q34 q28 q4) => have q416 := (fun (q412 : Tropic.Cmp q8 q34 q4 q27) => have q413 := (Tropic.Mag.plus _ _ _ _
                        (@Tropic.Mag.plus q8 q32 q15 _ q395 _ (@Tropic.Mag.weak q8 q32 q15 q34 q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q409 q411 (Tropic.Mag.twoMark q8 q15))) _
                        (@Tropic.Mag.plus q8 q32 q15 _ (@Tropic.Mag.weak q8 q32 q15 q34 q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) (Classical.byContradiction q408)
                        (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q15)) _ (@Tropic.Mag.weak q8 q32 q15 q34 q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q27 _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) q412
                        (@Tropic.Step.cmp_link q8 q34 q28 q4 q409 q411) (Tropic.Mag.twoMark q8 q15))) :); have q414 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ q413 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q414) :) :);
                        have q417 := (Tropic.X.D.small q8 true q4 true q27 q77 (Tropic.X.NF.atom q8 q27) q416 :); have q418 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q417 q95)
                        (@Tropic.X.D.good q8 _ q4 _ _ _ q93 q240) q331 :); have q419 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q4 _ 2 0 _ _ (@Tropic.X.D.good q8 _ q4 _ q30 _ q157
                        (Classical.byContradiction q160)) q167) q418 q336 :); have q424 := (fun (q420 : Tropic.Promo q8 false q4 q23) => have q421 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q420)
                        (Tropic.Step.cmp_link _ _ _ _ q409 q411) :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 q421 _
                        (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.strong q8 q32 q18 q10 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14) _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q420) (Tropic.Step.cmp_link _ _ _ _ q409 q411)
                        (Tropic.Mag.twoMark q8 q18))) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q409 q411
                        (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) (Classical.byContradiction q408)
                        (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18)))) (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q422) :) :); have q452 := (fun
                        (q410 : ¬Tropic.Promo q8 true q4 q31) => have q430 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q278 q410) q429 :); have q436 := (Tropic.X.D.plus _ _ _ _ _ _ q430
                        (Tropic.X.D.good _ _ q4 _ _ _ q118 q287) q435 :); have q443 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q109 q424) q436 q442 :); have q450 := (Tropic.X.D.doneNeg _ _ _ _ _
                        (Tropic.X.D.plus _ _ _ _ _ _ q419 q443 q449) (Tropic.X.NF.atom q8 q4) q135 :); have q451 := (Tropic.Step.sign_zero q8 q4 (trop_hnatCast (EjN 21 - n)) q450 :); (Tropic.Step.cmp_link _ _ _ _ q409 q411 q451 :) :);
                        have q453 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q452) :); have q454 := (Tropic.Step.cmp_link _ q34 _ _ q453 (Tropic.Step.cmp_link _ _ _ _ q409 q411) :);
                        have q455 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q145 q454 _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.plus q8 q32 q18 _
                        (@Tropic.Mag.strong q8 q32 q18 q10 q11 _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14) _ (@Tropic.Mag.weak q8 q32 q18 q34 q28 _
                        (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q409 q411 (Tropic.Mag.twoMark q8 q18))) _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q16 _
                        (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) (Classical.byContradiction q408) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q18)) _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q4 _ (Tropic.spot_intro q8 q32 15 q4 13 rfl rfl) q31 _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) q453 (Tropic.Step.cmp_link _ _ _ _ q409 q411) (Tropic.Mag.twoMark q8 q18))))
                        (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q455) :) :); have q458 := (Tropic.X.D.small q8 false q28 false q4 q85
                        (Tropic.X.NF.atom q8 q4) q457 :); have q463 := (fun (q397 : ¬Tropic.Cmp q8 q34 q28 q31) => have q460 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q278 q397) q362 :);
                        have q461 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q458 q460 q459) (Tropic.X.NF.atom q8 q28) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q408)
                        (Tropic.Step.cmp_z _ _ _ _ q43) q461 :) :); have q464 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q463) q411 :); have q468 := (fun (q396 : Tropic.Cmp q8 q34 q24 q28) =>
                        have q465 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _ (@Tropic.Mag.plus q8 q32 q18 _ q356 _ (@Tropic.Mag.plus q8 q32 q18 _ (@Tropic.Mag.weak q8 q32 q18 q34 q24 _
                        (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q28 _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q396 q184 (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q28 _
                        (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) q31 _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) (Classical.byContradiction q463) q411 (Tropic.Mag.twoMark q8 q18)))) :); have q466 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q145 q464 _ q465 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                        (Tropic.Mag.joinOut _ _ _ _ q53 q466) :) :); have q469 := (Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q468 q411 :);
                        have q470 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q395 _ q469) _ (@Tropic.Mag.plus q8 q32 q15 _ (@Tropic.Mag.weak q8 q32 q15 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q392 q184 (Tropic.Mag.twoMark q8 q15)) _ (@Tropic.Mag.plus q8 q32 q15 _ (@Tropic.Mag.weak q8 q32 q15 q34 q16 _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q28 _
                        (Tropic.spot_intro q8 q32 12 q28 13 rfl rfl) (Classical.byContradiction q408) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q15)) _ (@Tropic.Mag.weak q8 q32 q15 q34 q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q27 _ (Tropic.spot_intro q8 q32 11 q27 13 rfl rfl) q394 q231 (Tropic.Mag.twoMark q8 q15)))) :); have q471 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 3 q16 13 rfl rfl) q43 q14 _ q470 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                        (Tropic.Mag.joinOut _ _ _ _ q181 q471) :) :); have q474 := (Tropic.X.D.small q8 true q30 true q27 q77 (Tropic.X.NF.atom q8 q27) q473 :); have q485 := (Tropic.X.D.plus q8 true q30 q257 (@Cash.Proof.node (Hy ℝ)
                        (Tropic.X.NF.setup q8) q478 q251) q478 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q474 q239) q482 q484 :); have q491 := (fun (q486 : Tropic.Promo q8 false q30 q23) => have q487 := (Tropic.Step.cmp_link _ q34 _ _
                        (Tropic.Step.promo_cmp _ _ _ _ q486) q231 :); have q488 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _ (@Tropic.Mag.plus q8 q32 q18 _ q356 _ (@Tropic.Mag.plus q8 q32 q18 _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q392 q184 (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q486) q231 (Tropic.Mag.twoMark q8 q18)))) :);
                        have q489 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 q487 _ q488 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q489) :) :); have q492 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q109 q491) q274 :); have q510 := (fun
                        (q393 : ¬Tropic.Promo q8 true q30 q31) => have q493 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q278 q393) q362 :); have q504 := (Tropic.X.D.plus _ _ _ _ _ _ q492
                        (Tropic.X.D.plus _ _ _ _ _ _ q493 q294 q498) q503 :); have q508 := (Tropic.X.D.plus q8 true q30 q478 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q173 q501) q315 q485 q504 q507 :); have q509 := (@Iff.mpr
                        (q229 ≤ q28) (Tropic.Good q8 true true q30) (Tropic.Op.leSub q8 q29 q28) (Tropic.X.D.doneNeg _ _ _ _ _ q508 q157 q319) :); (q1 (Iff.mpr (@RTrop.le z.G q3 q5) q509) :) :); have q511 := (Tropic.Step.promo_cmp _ _ _ _
                        (Classical.byContradiction q510) :); have q512 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _ (@Tropic.Mag.plus q8 q32 q18 _ q356 _ (@Tropic.Mag.plus q8 q32 q18 _
                        (@Tropic.Mag.weak q8 q32 q18 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q30 _ (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q392 q184 (Tropic.Mag.twoMark q8 q18)) _ (@Tropic.Mag.weak q8 q32 q18 q34 q30 _
                        (Tropic.spot_intro q8 q32 13 q30 13 rfl rfl) q31 _ (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) q511 q231 (Tropic.Mag.twoMark q8 q18)))) :); have q513 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 14 q31 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q145 (Tropic.Step.cmp_link _ q34 _ _ q511 q231) _ q512 (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q513) :) :); have q520 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q157 q515) q519 :);
                        have q523 := (Tropic.X.D.plus q8 true q24 q165 q518 q79 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q390 q391) q520 q522 :); have q553 := (fun (q59 : ¬Tropic.Promo q8 true q24 q23) => have q542 := (Tropic.X.D.negate _ _ _ _ _
                        (Tropic.X.D.lack _ _ _ _ _ q109 q59) q112 :); have q548 := (Tropic.X.D.plus _ _ _ _ _ _ q542 (Tropic.X.D.plus _ _ _ _ _ _ q531 q536 q541) q547 :);
                        have q550 := (Tropic.X.D.plus q8 true q24 q79 q546 q539 q523 q548 q549 :); have q551 := (Tropic.X.D.doneNeg _ _ _ _ _ q550 (Tropic.X.NF.atom q8 q24) q533 :); (@Iff.mp (0 < q24) (¬Tropic.Good q8 true true q24)
                        (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q24) (@And.left _ _ (@Q_large _)) q551 :) :); have q554 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q553) :); have q555 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) _ _ (Tropic.spot_intro q8 q32 0 q11 13 rfl rfl) q58 (Tropic.Step.cmp_link _ q34 _ _ q554 q184) _ (@Tropic.Mag.plus q8 q32 q18 _ (Tropic.Mag.plus _ _ _ _ q340 _ q341) _
                        (@Tropic.Mag.plus q8 q32 q18 _ q356 _ (@Tropic.Mag.weak q8 q32 q18 q34 q24 _ (Tropic.spot_intro q8 q32 8 q24 13 rfl rfl) q23 _ (Tropic.spot_intro q8 q32 6 q23 13 rfl rfl) q554 q184 (Tropic.Mag.twoMark q8 q18))))
                        (@Tropic.checked q8 q32 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q555) :)
                      exact Classical.byContradiction q557)

namespace Menu
variable (d : Menu p)

set_option maxHeartbeats 4000000 in
theorem edge_count :
    ∃ J : NSA.Obj.{0}, z.G.Small J ∧ (EjS 20).Mod (hcard J) ∧
      (m.lip * z.G.res (hcard J) / d.denom).val =ₐ[payScale.v] 1 := by
  refine ⟨HFin (hnfloor (d.denom / m.lip).val), ?_, ?_⟩
  · exact Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q2 := Input.instLightGMarks z
                                let q3 := Scale.R.val (denom d / m.lip)
                                let q4 : (Hy ℝ) := hnatCast (hnfloor q3)
                                have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                let q8 := Ej 0
                                let q9 := Ej 5
                                let q10 := Tropic.Step.one q7
                                have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) q5
                                have q12 := Tropic.Step.cmp_link q7 (Scale.v compileScale) q9 q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                let q13 := Ej 14
                                let q14 := Ej 16
                                let q15 := Ej 19
                                let q16 := Scale.v z.G
                                let q17 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q9) q13) q14) q15) q16
                                have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q17)
                                have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                let q21 := Tropic.Step.cost q7 q13
                                let q22 := Tropic.Step.cost q7 q14
                                let q23 := Tropic.Step.cost q7 q15
                                let q24 := Scale.R.val (denom d)
                                let q25 := Scale.R.val m.lip
                                let q26 := q24 / q25
                                let q27 : (Hy ℝ) := hintCast (hfloor q3)
                                let q28 := max q27 0
                                let q29 := Tropic.Step.zero q7
                                let q30 := Tropic.Op.sub q7 q28 q29
                                let q31 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => Tropic.Step.cost q7 q9)) (Tropic.fork q7 3
                                                                   (fun h => q13) (Tropic.fork q7 4 (fun h => q21) fun h => q14))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q22) (Tropic.fork q7 7 (fun h => q15) fun h => q23))
                                  (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Ej 50) fun h => q4) (Tropic.fork q7 11 (fun h => q26) fun h => q30))) }
                                have q32 := Tropic.spot_intro q7 q31 2 (Tropic.Step.cost q7 q9) 9 rfl rfl
                                let q33 := Tropic.Step.two q7
                                have q34 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q31 1 q9 9 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q7 q17)
                                have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q32 q20) _ q34
                                have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q10 9 rfl rfl))) _ q35
                                have q37 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 q9 9 rfl rfl) q11 q12 _ q36 q37
                                have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl)
                                have q40 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q31 4 q21 9 rfl rfl) (@Tropic.Mag.rightMark q7 q17 _ q13 q19)
                                have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
                                have q42 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q13 q10) (@Iff.refl _) q41
                                have q43 := Tropic.Mag.weak q7 q31 q17 q33 q13 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q7 q31 3 q13 9 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q7 q31 4 q21 9 rfl rfl)
                                  (Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q7 q17)
                                have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q39) _ (Tropic.Mag.plus _ _ _ _ q40 _ q43)
                                have q45 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 3 q13 9 rfl rfl) q42 q12 _ q44 q45
                                have q47 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q22 9 rfl rfl) (@Tropic.Mag.rightMark q7 q17 _ q14 (Tropic.Mag.leftMark _ _ _ _ q18))
                                have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
                                have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q10) (@Iff.refl _) q48
                                have q50 := Tropic.Mag.weak q7 q31 q17 q33 q14 (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.spot_intro q7 q31 5 q14 9 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q7 q31 6 q22 9 rfl rfl)
                                  (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q7 q17)
                                have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q39) _ (Tropic.Mag.plus _ _ _ _ q47 _ q50)
                                have q52 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))))) 9 rfl rfl
                                have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 5 q14 9 rfl rfl) q49 q12 _ q51 q52
                                have q54 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q46) q53
                                have q55 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q31 8 q23 9 rfl rfl) (@Tropic.Mag.rightMark q7 q17 _ q15 q18)
                                have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
                                have q57 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) q56
                                have q58 := Tropic.Mag.weak q7 q31 q17 q33 q15 (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.spot_intro q7 q31 7 q15 9 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.spot_intro q7 q31 8 q23 9 rfl rfl)
                                  (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q7 q17)
                                have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q39) _ (Tropic.Mag.plus _ _ _ _ q55 _ q58)
                                have q60 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))))) 9 rfl rfl
                                have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q15 9 rfl rfl) q57 q12 _ q59 q60
                                have q62 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
                                have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (Ej 50) q10) (@Iff.refl _) q62
                                have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 9 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q63)
                                  (@Tropic.Mag.rightMark q7 q17 _ q16 (Tropic.Mag.rootMark q7 q17))
                                have q65 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))))) 9 rfl rfl
                                have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 (Ej 50) 9 rfl rfl) q63 q12 _ q64 q65
                                have q67 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q61) q66
                                have q68 := Tropic.X.G.upper q7 (XRTrop.residue z.G) q26 (XRTrop.val z.G (denom d / m.lip)) (@Eq.refl Bool true)
                                have q70 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
                                have q72 := fun (q69 : Tropic.Good q7 false false q24) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q29 q24) q70
                                  (Tropic.Step.of_zero q7 q24 true q69)
                                let q74 := Tropic.Op.inv q7 q25
                                let q76 := Q 510000000
                                have q77 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q8 q76)) (Tropic.Op.eqSub q7 q8 q76) (And.left (And.right (Ej_trigger 16)))
                                have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q76 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q79
                                have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q80
                                have q82 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q78 q81
                                have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q76) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q76) q82
                                have q84 := Tropic.X.D.good _ _ q76 _ _ _ q83 (Tropic.Step.of_zero _ _ false q77)
                                let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q85
                                have q89 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q88 q80
                                let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q76 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                                have q91 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q90 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q80 q88)
                                have q92 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q89 q91
                                have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                have q95 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q94)
                                have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q93 q95
                                have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q25) (Tropic.X.NF.atom q7 q13) (Tropic.X.NF.atom q7 q25) q96
                                have q98 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q13 q25)) (Tropic.Op.leSub q7 q13 q25) (@And.right _ _ (@lip_size z qi1 m))
                                have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q99 q93 q100
                                have q102 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q76 _ _ _ q97 q98) q101
                                have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q104 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q103 q81
                                have q105 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q13) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q13) q104
                                have q106 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q13)) (Tropic.Op.leSub q7 q8 q13) (@And.left _ _ (@Ej_trigger _))
                                have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q103 q107 q100
                                have q109 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q76 _ _ _ q105 q106) q108
                                let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q85
                                have q111 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q110 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q79)
                                have q112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q79) q110)
                                have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q103 q111 q112
                                have q114 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q90
                                have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q107 q93 q100
                                have q116 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q115 q114
                                have q120 := fun (q75 : ¬Tropic.Promo q7 true q76 q25) => have q87 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q76 _ q25 _ (@Tropic.X.NF.atom q7 q25) q75) q86 :);
                                  have q117 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q87 q84 q92) (Tropic.X.D.plus _ _ _ _ _ _ q102 q109 q113) q116 :); have q118 := (Tropic.X.D.doneNeg _ _ _ _ _ q117
                                  (Tropic.X.NF.atom q7 q76) q78 :); (@Iff.mp (0 < q76) (¬Tropic.Good q7 true true q76) (Tropic.Op.ltNot q7 q29 q76) (@And.left _ _ (@Q_large _)) q118 :)
                                have q121 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120)
                                have q124 := fun (q122 : Tropic.Good q7 false false q76) => @Iff.mp (0 < q76) (¬Tropic.Good q7 true true q76) (Tropic.Op.ltNot q7 q29 q76) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q76 true q122)
                                have q126 := fun (q73 : Tropic.Good q7 false false q74) => Tropic.Step.cmp_link _ q33 _ _ q121 q124 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q25 q74 rfl _ _) q73)
                                have q127 := Tropic.Step.prod_nz q7 q24 q74 q26 (Tropic.Op.divRow q7 q24 q25) q72 q126
                                have q128 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q17)
                                have q129 := Tropic.Mag.weak q7 q31 q17 q16 q26 (Tropic.Pack.spot (Nat.pow 9 11)) (Tropic.spot_intro q7 q31 11 q26 9 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 9 0))
                                  (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) q68 q127 q128
                                let q131 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q131
                                have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q132
                                have q134 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q28 q29) (Tropic.X.NF.atom q7 q28) (@Eq.refl (Hy ℝ) q29) q133
                                have q135 := Tropic.Op.aliasEq q7 q4 q28 (Cash.NSARules.hyper_nfloor q3)
                                have q136 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q131
                                have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 (@Eq.refl Bool true)
                                have q138 := Tropic.X.NF.scale q7 q28 q4 q132 q132 0 1 0 0 (@Eq.refl Bool true) q135 (Tropic.X.NF.atom q7 q28) q137
                                have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q131
                                have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q132
                                let q154 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q156 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q155 q153
                                have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q28 q27) (Tropic.X.NF.atom q7 q28) (Tropic.X.NF.atom q7 q27) q156
                                have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q155 q145 q100
                                let q160 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q74 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                have q161 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q160
                                have q162 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q161
                                have q163 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
                                have q164 := Tropic.X.NF.mul _ q24 _ q26 _ _ _ (Tropic.Op.divRow q7 q24 q25) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q74) q163
                                let q165 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 1 q160
                                let q166 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q165
                                have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q169 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q165
                                have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q172 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q154
                                have q173 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q172
                                have q174 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q171 q173
                                have q175 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q27 q26) (Tropic.X.NF.atom q7 q27) q164 q174
                                have q176 := @Iff.mp (q27 ≤ q3) (Tropic.Good q7 true true (Tropic.Op.sub q7 q27 q26)) (Tropic.Op.leSub q7 q27 q26) (@And.left _ _ (@Cash.NSARules.hyper_floor q3))
                                have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q178 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q154
                                have q179 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q172 q169 q178 q166 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
                                  (Tropic.X.NF.setup q7)) q177 q171 q100
                                have q180 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q175 q176) q179
                                have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q178
                                have q182 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q178 q166 q169 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q178 q171 q181
                                have q184 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q146
                                have q185 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) q172 q146 q178 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q146 q177 q184
                                have q200 := fun (q1 : ¬Scale.Mod z.G q4) => have q140 := (fun (q130 : ¬Tropic.Cmp q7 q33 q4 q30) => have q139 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q134 q130) q138 :);
                                  (Tropic.Step.cmp_z q7 q16 q4 q10 q1 q139 :) :); have q141 := (Tropic.Mag.weak q7 q31 q17 q33 q4 (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.spot_intro q7 q31 10 q4 9 rfl rfl) q30 (Tropic.Pack.spot
                                  (Nat.pow 9 12)) (Tropic.spot_intro q7 q31 12 q30 9 rfl rfl) (Classical.byContradiction q140) (Tropic.Step.cmp_z q7 q16 q4 q10 q1) (Tropic.Mag.twoMark q7 q17) :); have q151 := (fun
                                  (q143 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q28 q27)) => have q144 := (Tropic.Step.of_zero _ q30 true (Tropic.Op.maxComp q7 q27 q29 q143) :); have q147 := (Tropic.X.D.negate q7 true q4 q132 q146
                                  (Tropic.X.D.good _ _ q4 _ _ _ q134 q144) q145 :); have q149 := (Tropic.X.D.doneNeg q7 true q4 q146 q132 q147 q138 q148 :); have q150 := (Tropic.Step.sign_zero q7 q4 (@trop_hnatCast _) q149 :);
                                  (Tropic.Step.cmp_z q7 q16 q4 q10 q1 q150 :) :); have q152 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q151) :); have q159 := (Tropic.X.D.negate _ _ _ _ _
                                  (Tropic.X.D.good _ _ q30 _ _ _ q157 q152) q158 :); have q190 := (fun (q142 : ¬Tropic.Cmp q7 q33 q30 q26) => have q167 := (Tropic.X.D.small q7 true q30 true q26 q166 q164 q142 :);
                                  have q170 := (Tropic.X.D.negate q7 true q30 q166 q169 q167 q168 :); have q183 := (Tropic.X.D.plus q7 true q30 q169 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q178 q166) q178 q170 q180 q182 :);
                                  have q186 := (Tropic.X.D.plus q7 true q30 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q172 q146) q178 q146 q159 q183 q185 :); have q187 := (Tropic.X.D.good _ _ q4 _ _ _ q134
                                  (Tropic.X.D.doneNeg _ _ _ _ _ q186 q134 q148) :); have q188 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q187 q145) q138 q148 :); have q189 := (Tropic.Step.sign_zero q7 q4
                                  (@trop_hnatCast _) q188 :); (Tropic.Step.cmp_z q7 q16 q4 q10 q1 q189 :) :); have q195 := (fun (q191 : Tropic.Good q7 false false q30) => have q192 := (Tropic.X.D.good _ _ q4 _ _ _ q134
                                  (Tropic.Step.of_zero _ _ true q191) :); have q193 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q192 q145) q138 q148 :); have q194 := (Tropic.Step.sign_zero q7 q4 (@trop_hnatCast _) q193 :);
                                  (Tropic.Step.cmp_z q7 q16 q4 q10 q1 q194 :) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 12 q30 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 11 q26 9 rfl rfl)
                                  (Classical.byContradiction q190) q195 (Tropic.Mag.twoMark q7 q17) :); have q197 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q141 _ q196) :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro q7 q31 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q31 10 q4 9 rfl rfl) q1 q12 _ q197 (@Tropic.checked q7 q31 _ 9 rfl (@Eq.refl Bool true)) :);
                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q198) :)
                                exact Classical.byContradiction q200))
  rw [hcard_hFin]
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := Input.instLightGMarks z
     let q3 := Scale.R.val (denom d / m.lip)
     let q4 : (Hy ℝ) := hnatCast (hnfloor q3)
     have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Ej 0
     let q9 := Ej 5
     let q10 := Tropic.Step.one q7
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) q5
     have q12 := Tropic.Step.cmp_link q7 (Scale.v compileScale) q9 q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q13 := Ej 14
     let q14 := Ej 16
     let q15 := Ej 19
     let q16 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q9) q13) q14) q15
     let q17 := Ej 20
     let q18 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q16 q17) (Scale.v z.G)
     have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q18)
     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
     have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
     let q22 := Tropic.Step.cost q7 (Scale.v compileScale)
     let q23 := Scale.R.val (Scale.res z.G q15)
     let q24 := q15 - q23
     let q25 := Scale.R.val m.lip
     let q26 := Tropic.Op.inv q7 q25
     let q27 := Scale.R.val (denom d)
     let q28 := q27 / q25
     let q29 := Tropic.Op.inv q7 q23
     let q30 := q27 / Scale.R.val (tier z 19)
     let q31 := Q 510000000
     let q32 := Tropic.Step.cost q7 q31
     let q33 : (Hy ℝ) := hintCast (hfloor q3)
     let q34 := max q33 0
     let q35 := Tropic.Step.zero q7
     let q36 := Tropic.Op.sub q7 q34 q35
     let q37 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q22) (Tropic.fork q7 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q7 3 (fun h => q9)
                                        (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q9) fun h => q13))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q13) (Tropic.fork q7 7 (fun h => q14) fun h =>
                                        Tropic.Step.cost q7 q14)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q15) fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 11 (fun h => q17) fun h => Tropic.Step.cost q7 q17))))
                                        (Tropic.fork q7 18 (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h => Ej 50) (Tropic.fork q7 14 (fun h => q24) fun h => q4)) (Tropic.fork q7 16 (fun h => q25) (Tropic.fork q7 17 (fun h => q26) fun h =>
       q27))) (Tropic.fork q7 21 (Tropic.fork q7 19 (fun h => q28) (Tropic.fork q7 20 (fun h => q23) fun h => q29)) (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => q30) fun h => q32) (Tropic.fork q7 24 (fun h => q31) fun h => q36)))) }
     have q38 := Tropic.spot_intro q7 q37 4 (Tropic.Step.cost q7 q9) 29 rfl rfl
     have q39 := Tropic.Mag.marked _ _ _ _ _ q38 (Tropic.Mag.rightMark _ _ _ _ q21)
     let q40 := Tropic.Step.two q7
     have q41 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q7 q18)
     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q10 29 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q39 _ q41)
     have q43 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
     have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) q11 q12 _ q42 q43
     have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl)
     have q46 := Tropic.spot_intro q7 q37 6 (Tropic.Step.cost q7 q13) 29 rfl rfl
     have q47 := Tropic.Mag.marked _ _ _ _ _ q46 (@Tropic.Mag.rightMark q7 q18 _ q13 (Tropic.Mag.leftMark _ _ _ _ q20))
     have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q13 q10) (@Iff.refl _) q48
     have q50 := Tropic.Mag.weak q7 q37 q18 q40 q13 (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q7 q37 5 q13 29 rfl rfl) (Tropic.Step.cost q7 q13) (Tropic.Pack.spot (Nat.pow 29 6)) q46 (Tropic.Step.cost_lb q7 q13)
       (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q7 q18)
     have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q45) _ (Tropic.Mag.plus _ _ _ _ q47 _ q50)
     have q52 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))))) 29 rfl rfl
     have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 5 q13 29 rfl rfl) q49 q12 _ q51 q52
     have q54 := Tropic.spot_intro q7 q37 8 (Tropic.Step.cost q7 q14) 29 rfl rfl
     have q55 := Tropic.Mag.marked _ _ _ _ _ q54 (@Tropic.Mag.rightMark q7 q18 _ q14 q20)
     have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
     have q57 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q14 q10) (@Iff.refl _) q56
     have q58 := Tropic.Mag.weak q7 q37 q18 q40 q14 (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q7 q37 7 q14 29 rfl rfl) (Tropic.Step.cost q7 q14) (Tropic.Pack.spot (Nat.pow 29 8)) q54 (Tropic.Step.cost_lb q7 q14)
       (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q7 q18)
     have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q45) _ (Tropic.Mag.plus _ _ _ _ q55 _ q58)
     have q60 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) 29 rfl rfl
     have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 7 q14 29 rfl rfl) q57 q12 _ q59 q60
     have q62 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q53) q61
     have q63 := Tropic.spot_intro q7 q37 10 (Tropic.Step.cost q7 q15) 29 rfl rfl
     have q64 := Tropic.Mag.marked _ _ _ _ _ q63 (@Tropic.Mag.rightMark q7 q18 _ q15 (Tropic.Mag.leftMark _ _ _ _ q19))
     have q65 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
     have q66 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) q65
     have q67 := Tropic.Mag.weak q7 q37 q18 q40 q15 (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) (Tropic.Step.cost q7 q15) (Tropic.Pack.spot (Nat.pow 29 10)) q63 (Tropic.Step.cost_lb q7 q15)
       (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 q18)
     have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q45) _ (Tropic.Mag.plus _ _ _ _ q64 _ q67)
     have q69 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) 29 rfl rfl
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) q66 q12 _ q68 q69
     have q71 := Tropic.spot_intro q7 q37 12 (Tropic.Step.cost q7 q17) 29 rfl rfl
     have q72 := Tropic.Mag.marked _ _ _ _ _ q71 (Tropic.Mag.rightMark _ _ _ _ q19)
     have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
     have q74 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q17 q10) (@Iff.refl _) q73
     have q75 := Tropic.Mag.weak q7 q37 q18 q40 q17 (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro q7 q37 11 q17 29 rfl rfl) (Tropic.Step.cost q7 q17) (Tropic.Pack.spot (Nat.pow 29 12)) q71 (Tropic.Step.cost_lb q7 q17)
       (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q7 q18)
     have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q45) _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)
     have q77 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) 29 rfl rfl
     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 11 q17 29 rfl rfl) q74 q12 _ q76 q77
     have q79 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q70) q78
     have q80 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
     have q81 := @Iff.mp _ (¬Tropic.Cmp q7 q17 (Ej 50) q10) (@Iff.refl _) q80
     have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 13 (Ej 50) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q81) (@Tropic.Mag.rightMark q7 q18 _ _
       (Tropic.Mag.rootMark q7 q18))
     have q83 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 13))))) 29 rfl rfl
     have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 13 (Ej 50) 29 rfl rfl) q81 q12 _ q82 q83
     have q87 := fun (q85 : ¬Tropic.Cmp q7 (Scale.v z.G) q15 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q7 q18 _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q84) (@Tropic.Mag.forceOut q7 q37 q18 _ q10 _
       (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q15 _ (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) q85 q12 _ q68 q69))
     have q88 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q87)
     have q89 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.G) q10 q24) (@Iff.refl _) q88
     have q91 := Iff.mp (@RTrop.lt z.G 0 (denom d / tier z 19)) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
     have q93 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
     have q95 := fun (q92 : ¬Tropic.Good q7 true false q27) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q27) (¬Tropic.Good q7 true true q27) (Tropic.Op.ltNot q7 q35 q27) q93 (Tropic.Step.sign_cover _ _ q92)
     let q97 := Scale.v (EjS 20)
     let q98 := Tropic.Mag.join q7 q16 q97
     have q99 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q98)
     have q100 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q99)
     have q101 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q100)
     have q102 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q7 q98)
     have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q101) _ q102
     have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q37 _ _ q45) _ q103
     have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) q11 q12 _ q104 q43
     have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q45) _ (@Tropic.Mag.plus q7 q37 q98 _ (@Tropic.Mag.marked q7 q37 q98 q13 _ q46 (@Tropic.Mag.rightMark q7 q98 _ q13 q100)) _ (@Tropic.Mag.weak q7 q37 q98 q40 q13 _
       (Tropic.spot_intro q7 q37 5 q13 29 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q7 q98)))
     have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 5 q13 29 rfl rfl) q49 q12 _ q106 q52
     have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q45) _ (@Tropic.Mag.plus q7 q37 q98 _ (@Tropic.Mag.marked q7 q37 q98 q14 _ q54 (@Tropic.Mag.rightMark q7 q98 _ q14 (Tropic.Mag.leftMark _ _ _ _ q99))) _
       (@Tropic.Mag.weak q7 q37 q98 q40 q14 _ (Tropic.spot_intro q7 q37 7 q14 29 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q7 q98)))
     have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 7 q14 29 rfl rfl) q57 q12 _ q108 q60
     have q110 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q107) q109
     have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q45) _ (@Tropic.Mag.plus q7 q37 q98 _ (@Tropic.Mag.marked q7 q37 q98 q15 _ q63 (@Tropic.Mag.rightMark q7 q98 _ q15 q99)) _ (@Tropic.Mag.weak q7 q37 q98 q40 q15 _
       (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 q98)))
     have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) q66 q12 _ q111 q69
     have q113 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q98)
     have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 11 q17 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q74) q113
     have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 11 q17 29 rfl rfl) q74 q12 _ q114 (@Tropic.checked q7 q37 _ 29 rfl rfl)
     have q116 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q112) q115
     have q118 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q8 q31)) (Tropic.Op.eqSub q7 q8 q31) (And.left (And.right (Ej_trigger 16)))
     have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q31 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q120 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q120
     have q122 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q121
     have q123 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q119 q122
     have q124 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q31) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q31) q123
     have q125 := Tropic.X.D.good _ _ q31 _ _ _ q124 (Tropic.Step.of_zero _ _ false q118)
     let q126 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q126
     have q130 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q129 q121
     let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q31 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q132 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q131 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q121 q129)
     have q133 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q130 q132
     have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q135 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q136 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q135)
     have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q134 q136
     have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q25) (Tropic.X.NF.atom q7 q13) (Tropic.X.NF.atom q7 q25) q137
     have q139 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q13 q25)) (Tropic.Op.leSub q7 q13 q25) (@And.right _ _ (@lip_size z qi1 m))
     have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q140 q134 q141
     have q143 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q31 _ _ _ q138 q139) q142
     have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q145 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q144 q122
     have q146 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q8 q13) (Tropic.X.NF.atom q7 q8) (Tropic.X.NF.atom q7 q13) q145
     have q147 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q13)) (Tropic.Op.leSub q7 q8 q13) (@And.left _ _ (@Ej_trigger _))
     have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q144 q148 q141
     have q150 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q31 _ _ _ q146 q147) q149
     let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q126
     have q152 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q151 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q120)
     have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q120) q151)
     have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q144 q152 q153
     have q155 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q131
     have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q148 q134 q141
     have q157 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q156 q155
     have q161 := fun (q117 : ¬Tropic.Promo q7 true q31 q25) => have q128 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q31 _ q25 _ (@Tropic.X.NF.atom q7 q25) q117) q127 :); have q158 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q128 q125 q133) (Tropic.X.D.plus _ _ _ _ _ _ q143 q150 q154) q157 :); have q159 := (Tropic.X.D.doneNeg _ _ _ _ _ q158 (Tropic.X.NF.atom q7 q31) q119 :);
       (@Iff.mp (0 < q31) (¬Tropic.Good q7 true true q31) (Tropic.Op.ltNot q7 q35 q31) (@And.left _ _ (@Q_large _)) q159 :)
     have q162 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q161)
     have q165 := fun (q163 : Tropic.Good q7 false false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q7 true true q31) (Tropic.Op.ltNot q7 q35 q31) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q31 true q163)
     have q166 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q37 16 q25 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 17 q26 29 rfl rfl) (@Eq.refl (Hy ℝ) q26) (Tropic.Step.cmp_link _ q40 _ _ q162 q165)
     have q167 := Tropic.Mag.ofUnit _ _ q98 _ (Tropic.Mag.negUnit _ _ _ q166)
     have q170 := fun (q168 : Tropic.Good q7 false false q27) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q27) (¬Tropic.Good q7 true true q27) (Tropic.Op.ltNot q7 q35 q27) q93 (Tropic.Step.of_zero q7 q27 true q168)
     have q173 := fun (q171 : Tropic.Good q7 false false q26) => Tropic.Step.cmp_link _ q40 _ _ q162 q165 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q25 q26 (@Eq.refl (Hy ℝ) q26) _ _) q171)
     have q174 := Tropic.Step.prod_nz q7 q27 q26 q28 (Tropic.Op.divRow q7 q27 q25) q170 q173
     have q175 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q37 18 q27 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 17 q26 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 19 q28 29 rfl rfl) (Tropic.Op.divRow q7 q27 q25) q174
     let q178 := Scale.R.val (denom d / tier z 19)
     have q180 := fun (q176 : Tropic.Good q7 false false q23) => have q177 := (Tropic.Step.prod_sign q7 q27 q29 q30 (Tropic.Op.divRow q7 q27 q23) false true (Classical.byContradiction q95) (@Iff.mpr _ _
       (Tropic.Step.inv_good q7 q23 q29 rfl true true) (@Tropic.Step.of_zero q7 q23 _ q176)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q178) (¬Tropic.Good q7 true true q30) (Tropic.Op.ltNot q7 q35 q30) q91 q177 :)
     have q181 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q37 20 q23 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 21 q29 29 rfl rfl) (@Eq.refl (Hy ℝ) q29) q180
     have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q98 _ q175) _ (Tropic.Mag.ofUnit _ _ q98 _ q181)
     have q188 := fun (q183 : Tropic.Good q7 false false q29) => have q184 := (Tropic.Step.of_zero q7 q23 true (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q23 q29 (@Eq.refl (Hy ℝ) q29) _ _) q183) :); have q185 := (Iff.mpr
       (Tropic.Step.inv_good q7 q23 q29 rfl true true) q184 :); have q186 := (Tropic.Step.prod_sign q7 q27 q29 q30 (Tropic.Op.divRow q7 q27 q23) false true (Classical.byContradiction q95) q185 :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q178) (¬Tropic.Good q7 true true q30) (Tropic.Op.ltNot q7 q35 q30) q91 q186 :)
     have q189 := Tropic.Step.prod_nz q7 q27 q29 q30 (Tropic.Op.divRow q7 q27 q23) q170 q188
     have q190 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q37 18 q27 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 21 q29 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 22 q30 29 rfl rfl) (Tropic.Op.divRow q7 q27 q23) q189
     have q191 := Tropic.Mag.ofUnit _ _ q98 _ (Tropic.Mag.negUnit _ _ _ q190)
     have q192 := And.left (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
     have q193 := Tropic.Mag.ofUnit _ _ q98 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q194 := Tropic.spot_intro q7 q37 2 (Scale.v compileScale) 29 rfl rfl
     have q196 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q199 := fun (q197 : Tropic.Good q7 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q197)
     have q204 := fun (q195 : Tropic.Cmp q7 q40 q22 q10) => have q200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q195 q199 (Tropic.Mag.twoMark q7 q8) :);
       have q201 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q196 _ q200) (@Tropic.checked q7 q37 _ 29 rfl rfl) :); have q202 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) q201 :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 3 q9 29 rfl rfl) q11 q12 _ q202 (@Tropic.checked q7 q37 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q203 :)
     have q205 := Tropic.Mag.weak q7 q37 q98 q40 q22 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) (Scale.v compileScale) (Tropic.Pack.spot (Nat.pow 29 2)) q194 (Tropic.Step.cost_ub _ _ q204) q199
       (Tropic.Mag.twoMark q7 q98)
     have q206 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_ub _ _ q204) q199
     have q207 := Tropic.Mag.weak _ _ _ _ _ _ q194 _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q206 q101
     have q208 := Tropic.Mag.plus _ _ _ _ q193 _ (Tropic.Mag.plus _ _ _ _ q205 _ q207)
     have q209 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) _ q208 (@Tropic.checked q7 q37 _ 29 rfl rfl)
     have q210 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 22 q30 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q192 q189 q209
     have q211 := Tropic.Mag.marked _ _ _ _ _ q63 (@Tropic.Mag.rightMark q7 q98 _ q15 q99)
     have q212 := Tropic.Mag.plus _ _ _ _ q191 _ (Tropic.Mag.plus _ _ _ _ q210 _ q211)
     have q213 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q167 _ q182) _ q212
     have q214 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 q98)
     have q215 := Tropic.Mag.scaleLB _ _ q98 _ _ (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl)
     have q217 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q220 := fun (q218 : Tropic.Good q7 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q218)
     have q224 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) (Tropic.Step.cost_lb q7 q31) q165 (Tropic.Mag.rootMark q7 q40)
     have q226 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q31 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q227 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))))))) 29 rfl rfl
     have q229 := fun (q216 : Tropic.Cmp q7 q40 q32 q10) => have q221 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q216 q220 (Tropic.Mag.rootMark q7 q40) :);
       have q222 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q217 _ q221) (@Tropic.checked q7 q37 _ 29 rfl rfl) :); have q223 := (Tropic.Mag.marked q7 q37 q40 q31
       (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) q222 :); have q225 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q45) _ (Tropic.Mag.plus _ _ _ _ q223 _ q224) :);
       have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl) q226 q12 _ q225 q227 :); (Tropic.Mag.finish _ _ q228 :)
     have q230 := Tropic.Mag.weak q7 q37 q98 q40 q32 (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl)
       (Tropic.Step.cost_ub _ _ q229) q220 (Tropic.Mag.twoMark q7 q98)
     have q231 := Tropic.Mag.plus _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q215 _ q230)
     let q233 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q34 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q234 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q233
     have q235 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q234
     have q236 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q34 q35) (Tropic.X.NF.atom q7 q34) (@Eq.refl (Hy ℝ) q35) q235
     have q237 := Tropic.Op.aliasEq q7 q4 q34 (Cash.NSARules.hyper_nfloor q3)
     have q238 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q233
     have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 (@Eq.refl Bool true)
     have q240 := Tropic.X.NF.scale q7 q34 q4 q234 q234 0 1 0 0 (@Eq.refl Bool true) q237 (Tropic.X.NF.atom q7 q34) q239
     have q244 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 16 q25 29 rfl rfl) q162 q165 (Tropic.Mag.twoMark q7 q98)
     have q248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q250 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q255 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q234
     let q256 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q257 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q258 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q257 q255
     have q259 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q34 q33) (Tropic.X.NF.atom q7 q34) (Tropic.X.NF.atom q7 q33) q258
     have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q257 q248 q141
     let q262 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q263 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q262
     have q264 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q27 _ _ _ 1 q263
     have q265 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 (@Eq.refl Bool true)
     have q266 := Tropic.X.NF.mul _ q27 _ q28 _ _ _ (Tropic.Op.divRow q7 q27 q25) (Tropic.X.NF.atom q7 q27) (Tropic.X.NF.atom q7 q26) q265
     let q267 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 1 q262
     have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q267 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q267 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q272 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q256)
     have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q271 q272
     have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q33 q28) (Tropic.X.NF.atom q7 q33) q266 q273
     have q275 := @Iff.mp (q33 ≤ q3) (Tropic.Good q7 true true (Tropic.Op.sub q7 q33 q28)) (Tropic.Op.leSub q7 q33 q28) (@And.left _ _ (@Cash.NSARules.hyper_floor q3))
     have q276 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q277 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q256) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q267) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q256) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q267) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) q276 q271 q141
     have q278 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q36 _ _ _ q274 q275) q277
     have q279 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q256)
     have q280 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q271 q279
     have q281 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q233)
     have q282 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q276 q281
     let q299 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q300 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q299
     have q302 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q303 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q300
     let q304 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q305 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q306 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q305 q303
     have q307 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q15 q23) (Tropic.X.NF.atom q7 q15) (Tropic.X.NF.atom q7 q23) q306
     let q308 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q304
     have q310 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q311 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q308
     have q312 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q7) q308 q300 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q299) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q308 q310 q311
     have q321 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q322 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) _ _ q194 (Tropic.Step.cost_ub _ _ q204) q199 (Tropic.Mag.twoMark q7 q18)
     have q323 := Tropic.Mag.weak _ _ _ _ _ _ q194 _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q206 (Tropic.Mag.rightMark _ _ _ _ q21)
     have q324 := Tropic.Mag.plus _ _ _ _ q321 _ (Tropic.Mag.plus _ _ _ _ q322 _ q323)
     have q325 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q22 29 rfl rfl) _ q324 (@Tropic.checked q7 q37 _ 29 rfl (@Eq.refl Bool true))
     have q326 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 22 q30 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q192 q189 q325
     have q327 := Tropic.Mag.plus _ _ _ _ q326 _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.scaleLB q7 q37 q18 q31 _ (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl)) _ (@Tropic.Mag.weak q7 q37 q18 q40 q32 _
       (Tropic.spot_intro q7 q37 23 q32 29 rfl rfl) q31 _ (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl) (Tropic.Step.cost_ub _ _ q229) q220 (Tropic.Mag.twoMark q7 q18)))
     have q331 := fun (q1 : ¬Scale.Mod (EjS 20) q4) => have q242 := (fun (q232 : ¬Tropic.Cmp q7 q40 q4 q36) => have q241 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q236 q232) q240 :);
       (Tropic.Step.cmp_z q7 q97 q4 q10 q1 q241 :) :); have q243 := (Tropic.Mag.weak q7 q37 q98 q40 q4 (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q7 q37 15 q4 29 rfl rfl) q36 (Tropic.Pack.spot (Nat.pow 29 25))
       (Tropic.spot_intro q7 q37 25 q36 29 rfl rfl) (Classical.byContradiction q242) (Tropic.Step.cmp_z q7 q97 q4 q10 q1) (Tropic.Mag.twoMark q7 q98) :); have q253 := (fun (q246 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q34 q33)) =>
       have q247 := (Tropic.Step.of_zero _ q36 true (Tropic.Op.maxComp q7 q33 q35 q246) :); have q249 := (Tropic.X.D.negate q7 true q4 q234 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q233)
       (Tropic.X.D.good _ _ q4 _ _ _ q236 q247) q248 :); have q251 := (Tropic.X.D.doneNeg q7 true q4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q233) q234 q249 q240 q250 :); have q252 := (Tropic.Step.sign_zero q7 q4
       (@trop_hnatCast _) q251 :); (Tropic.Step.cmp_z q7 q97 q4 q10 q1 q252 :) :); have q254 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q253) :); have q261 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q36 _ _ _ q259 q254) q260 :); have q287 := (fun (q245 : ¬Tropic.Cmp q7 q40 q36 q28) => have q268 := (Tropic.X.D.small q7 true q36 true q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
       (⟨1, 0, 0⟩) q267) q266 q245 :); have q270 := (Tropic.X.D.negate q7 true q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q267) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q267) q268 q269 :);
       have q283 := (Tropic.X.D.plus _ _ _ _ _ _ q261 (Tropic.X.D.plus _ _ _ _ _ _ q270 q278 q280) q282 :); have q284 := (Tropic.X.D.good _ _ q4 _ _ _ q236 (Tropic.X.D.doneNeg _ _ _ _ _ q283 q236 q250) :);
       have q285 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q284 q248) q240 q250 :); have q286 := (Tropic.Step.sign_zero q7 q4 (@trop_hnatCast _) q285 :); (Tropic.Step.cmp_z q7 q97 q4 q10 q1 q286 :) :); have q291 := (fun
       (q288 : Tropic.Good q7 false false q36) => have q289 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q7 _ q4 q234 _ (@Tropic.X.D.good q7 _ q4 _ q36 q234 q236 (@Tropic.Step.of_zero q7 q36 _ q288)) q248) q240 q250 :);
       have q290 := (Tropic.Step.sign_zero q7 q4 (@trop_hnatCast _) q289 :); (Tropic.Step.cmp_z q7 q97 q4 q10 q1 q290 :) :); have q292 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 25 q36 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q37 19 q28 29 rfl rfl) (Classical.byContradiction q287) q291 (Tropic.Mag.twoMark q7 q98) :); have q298 := (fun (q96 : Tropic.Promo q7 true q23 q15) => have q293 := (Tropic.Mag.weak _ _ _ q40 _ _
       (Tropic.spot_intro q7 q37 20 q23 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 9 q15 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q96) q180 (Tropic.Mag.twoMark q7 q98) :); have q294 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q243 _ q244) _ (Tropic.Mag.plus _ _ _ _ q292 _ q293) :); have q295 := (Tropic.Mag.plus _ _ _ _ q213 _ (Tropic.Mag.plus _ _ _ _ q231 _ q294) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 15 q4 29 rfl rfl) q1 q12 _ q295 (@Tropic.checked q7 q37 _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q296) :) :);
       have q301 := (Tropic.X.D.lack q7 q23 true q15 q300 (Tropic.X.NF.atom q7 q15) q298 :); have q318 := (fun (q90 : ¬Tropic.Promo q7 false q23 q24) => have q309 := (Tropic.X.D.lack q7 q23 false q24 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q7) q308 q300) q307 q90 :); have q313 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q301 q302) q309 q312 :); have q314 := (Tropic.X.D.doneNeg _ _ _ _ _ q313 (Tropic.X.NF.atom q7 q23) q305 :);
       have q315 := (Iff.mpr (Tropic.Step.inv_good q7 q23 q29 rfl true true) q314 :); have q316 := (Tropic.Step.prod_sign q7 q27 q29 q30 (Tropic.Op.divRow q7 q27 q23) false true (Classical.byContradiction q95) q315 :); (@Iff.mp (@LT.lt
       (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q178) (¬Tropic.Good q7 true true q30) (Tropic.Op.ltNot q7 q35 q30) q91 q316 :) :); have q319 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q318) :);
       have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.ofUnit q7 q37 q18 _ (Tropic.Mag.negUnit _ _ _ q45)) _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.strong q7 q37 q18 q97 q10 _
       (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q4 _ (Tropic.spot_intro q7 q37 15 q4 29 rfl rfl) q1 q12) _ (@Tropic.Mag.ofUnit q7 q37 q18 _ (Tropic.Mag.negUnit _ _ _ q166)))) _ (@Tropic.Mag.plus q7 q37 q18 _
       (@Tropic.Mag.ofUnit q7 q37 q18 _ q175) _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.ofUnit q7 q37 q18 _ q181) _ (@Tropic.Mag.ofUnit q7 q37 q18 _ (Tropic.Mag.negUnit _ _ _ q190)))) :); have q328 := (Tropic.Mag.plus _ _ _ _ q327 _
       (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.weak q7 q37 q18 q40 q4 _ (Tropic.spot_intro q7 q37 15 q4 29 rfl rfl) q36 _ (Tropic.spot_intro q7 q37 25 q36 29 rfl rfl) (Classical.byContradiction q242)
       (Tropic.Step.cmp_z q7 q97 q4 q10 q1) (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.weak q7 q37 q18 q40 q31 _ (Tropic.spot_intro q7 q37 24 q31 29 rfl rfl) q25 _ (Tropic.spot_intro q7 q37 16 q25 29 rfl rfl) q162 q165
       (Tropic.Mag.twoMark q7 q18))) _ (@Tropic.Mag.plus q7 q37 q18 _ (@Tropic.Mag.weak q7 q37 q18 q40 q36 _ (Tropic.spot_intro q7 q37 25 q36 29 rfl rfl) q28 _ (Tropic.spot_intro q7 q37 19 q28 29 rfl rfl)
       (Classical.byContradiction q287) q291 (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.weak q7 q37 q18 q40 q23 _ (Tropic.spot_intro q7 q37 20 q23 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q37 14 q24 29 rfl rfl) q319 q180
       (Tropic.Mag.twoMark q7 q18)))) :); have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 14 q24 29 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q10 29 rfl rfl) q89 (Tropic.Step.cmp_link _ q40 _ _ q319 q180) _
       (Tropic.Mag.plus _ _ _ _ q320 _ q328) (@Tropic.checked q7 q37 _ 29 rfl (@Eq.refl Bool true)) :); have q330 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q84) q329 :); (Tropic.Mag.finish _ _ q330 :)
     exact Classical.byContradiction q331)
  let x := z.G.res (hnfloor (d.denom / m.lip).val)
  have e : m.lip * x / d.denom = 1 + (x - d.denom / m.lip) * (m.lip/d.denom) := by
    have l : m.lip ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := Input.instLightGMarks z
                              let q3 := m.lip
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 510000000
                              let q7 := Scale.R.val q3
                              let q11 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q14 := Ej 14
                              have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q16
                              have q18 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q17
                              have q19 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q15 q18
                              have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q7) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q7) q19
                              have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q14 q7)) (Tropic.Op.leSub q5 q14 q7) (@And.right _ _ (@lip_size z qi1 m))
                              have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q24 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q22 q15 q23
                              have q25 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q20 q21) q24
                              have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q16)
                              have q27 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q15 q26
                              let q29 := Ej 0
                              have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31)
                              have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q30 q32
                              have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q14) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q14) q33
                              have q35 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q29 q14)) (Tropic.Op.leSub q5 q29 q14) (@And.left _ _ (@Ej_trigger _))
                              have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q36 q30 q23
                              have q38 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q34 q35) q37
                              have q39 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q29 q6)) (Tropic.Op.eqSub q5 q29 q6) (And.left (And.right (Ej_trigger 0)))
                              have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q41 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q40 q32
                              have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q6) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q6) q41
                              have q43 := Tropic.X.D.good _ _ q6 _ _ _ q42 (Tropic.Step.of_zero _ _ false q39)
                              have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q17
                              have q46 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q31) q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31) (@Cash.Proof.z
                                (Hy ℝ) (Tropic.X.NF.setup q5)) q17 q44 q45
                              let q47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                              have q48 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q17 q47
                              have q49 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q46 q48
                              have q50 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q47
                              have q51 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q17 q47 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q16) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q47 q30 q50
                              have q55 := fun (q1 : ¬q3 ≠ 0) => have q9 := (fun (q8 : ¬q3 = 0) => q1 (Iff.mpr (Iff.refl (¬q3 = 0)) q8) :); have q10 := (@Iff.mp _ (Tropic.Good q5 false false q7) (@RTrop.eq z.G q3 0)
                                (Classical.byContradiction q9) :); have q12 := (Tropic.X.D.good q5 true q6 true q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q11) (Tropic.X.NF.atom q5 q7)
                                (Tropic.Step.of_zero q5 q7 true q10) :); have q28 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q12 q13) q25 q27 :); have q52 := (Tropic.X.D.plus _ _ _ _ _ _ q28
                                (Tropic.X.D.plus _ _ _ _ _ _ q38 q43 q49) q51 :); have q53 := (Tropic.X.D.doneNeg _ _ _ _ _ q52 (Tropic.X.NF.atom q5 q6) q40 :);
                                (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) q53 :)
                              exact Classical.byContradiction q55)
    field_simp [d.denom_pos.ne']
    ring
  rw [e]
  unfold x
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := denom d
   have q3 := Input.instLightGMarks z
   let q4 := m.lip
   let q5 := q2 / q4
   let q6 := Scale.R.val q5
   let q7 : (Hy ℝ) := hnatCast (hnfloor q6)
   let q8 := Scale.res z.G q7
   let q9 := q8 - q5
   let q10 := q9 * (q4 / q2)
   let q11 := Scale.R.val (1 + q10)
   have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q15 := Ej 0
   let q16 := Ej 5
   let q17 := Tropic.Step.one q14
   have q18 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q17) (@Iff.refl _) q12
   let q19 := Scale.v compileScale
   have q20 := Tropic.Step.cmp_link q14 q19 q16 q17 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
   let q21 := Tropic.Mag.join q14 q15 q16
   let q22 := Ej 14
   let q23 := Tropic.Mag.join q14 q21 q22
   let q24 := Ej 16
   let q25 := Tropic.Mag.join q14 q23 q24
   have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q25)
   have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
   let q28 := Tropic.Step.cost q14 (Scale.v payScale)
   let q29 := Tropic.Step.cost q14 q19
   let q30 := Tropic.Step.cost q14 (Scale.v (EjS 16))
   let q31 := Tropic.Step.cost q14 q22
   let q32 := Tropic.Step.cost q14 q24
   let q33 := Ej 19
   let q34 := Scale.R.val q2
   let q35 := Tropic.Op.inv q14 q34
   let q36 := Scale.R.val q4
   let q37 := q36 / q34
   let q38 := Scale.R.val q8
   let q39 := q38 - q6
   let q40 := Scale.R.val q9 * Scale.R.val (q4 / q2)
   let q41 := q11 - 1
   let q42 := Scale.R.val (Scale.res z.G q33)
   let q43 := Tropic.Op.inv q14 q42
   let q44 := q34 / Scale.R.val (tier z 19)
   let q45 : (Hy ℝ) := hintCast (hfloor q6)
   let q46 := q34 / q36
   let q47 := Tropic.Op.sub q14 q45 q46
   let q48 := Tropic.Step.cost q14 q33
   let q49 := q33 - q42
   let q50 := Tropic.Op.inv q14 q36
   let q51 := q7 - q38
   let q52 := max q45 0
   let q53 := Tropic.Step.zero q14
   let q54 := Tropic.Op.sub q14 q52 q53
   let q55 : (Tropic.Basis q14) := { base := 31, env := Tropic.fork q14 15 (Tropic.fork q14 7 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q28) fun h => q17) (Tropic.fork q14 2 (fun h => Scale.v payScale) fun h =>
                                       q29)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q19) fun h => q30) (Tropic.fork q14 6 (fun h => Scale.v (EjS 16)) fun h => q16))) (Tropic.fork q14 11 (Tropic.fork q14 9 (Tropic.fork q14 8
                                       (fun h => Tropic.Step.cost q14 q16) fun h => q22) (Tropic.fork q14 10 (fun h => q31) fun h => q24)) (Tropic.fork q14 13 (Tropic.fork q14 12 (fun h => q32) fun h => q33) (Tropic.fork q14 14 (fun h =>
                                       q34) fun h => q35)))) (Tropic.fork q14 23 (Tropic.fork q14 19 (Tropic.fork q14 17 (Tropic.fork q14 16 (fun h => q36) fun h => q37) (Tropic.fork q14 18 (fun h => q39) fun h => q40)) (Tropic.fork q14 21
     (Tropic.fork q14 20 (fun h => q41) fun h => q42) (Tropic.fork q14 22 (fun h => q43) fun h => q44))) (Tropic.fork q14 27 (Tropic.fork q14 25 (Tropic.fork q14 24 (fun h => q47) fun h => q48) (Tropic.fork q14 26 (fun h => Ej 50) fun h =>
     q49)) (Tropic.fork q14 29 (Tropic.fork q14 28 (fun h => q50) fun h => q46) (Tropic.fork q14 30 (fun h => q51) (Tropic.fork q14 31 (fun h => q7) fun h => q54))))) }
   have q56 := Tropic.spot_intro q14 q55 8 (Tropic.Step.cost q14 q16) 31 rfl rfl
   let q57 := Tropic.Step.two q14
   have q58 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q25)
   have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q56 q27) _ q58
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q17 31 rfl rfl))) _ q59
   have q61 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))) 31 rfl rfl
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) q18 q20 _ q60 q61
   have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl)
   have q64 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q26)
   have q65 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q66 := @Iff.mp _ (¬Tropic.Cmp q14 q16 q22 q17) (@Iff.refl _) q65
   have q67 := Tropic.Mag.weak q14 q55 q25 q57 q22 (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl)
     (Tropic.Step.cost_lb q14 q22) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q14 q25)
   have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q63) _ (Tropic.Mag.plus _ _ _ _ q64 _ q67)
   have q69 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) 31 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q66 q20 _ q68 q69
   have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q25)
   have q72 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q55 12 q32 31 rfl rfl) q71
   have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
   have q74 := @Iff.mp _ (¬Tropic.Cmp q14 q22 q24 q17) (@Iff.refl _) q73
   have q75 := Tropic.Mag.weak q14 q55 q25 q57 q24 (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) q32 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q14 q55 12 q32 31 rfl rfl)
     (Tropic.Step.cost_lb q14 q24) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q14 q25)
   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q63) _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)
   have q77 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) 31 rfl rfl
   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) q74 q20 _ q76 q77
   have q79 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q70) q78
   have q81 := Iff.mp (@RTrop.lt z.G 0 q2) (@And.left _ _ (@denom_size z qi1 m p d))
   have q85 := fun (q80 : Tropic.Good q14 false false q34) => have q82 := (Iff.mpr (Tropic.Step.inv_good q14 q34 q35 rfl false false) q80 :); have q83 := (Iff.mp (Tropic.Step.inv_good q14 q34 q35 rfl true true)
     (Tropic.Step.of_zero _ _ true q82) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q34) (¬Tropic.Good q14 true true q34) (Tropic.Op.ltNot q14 q53 q34) q81 q83 :)
   have q86 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q55 14 q34 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 15 q35 31 rfl rfl) (@Eq.refl (Hy ℝ) q35) q85
   have q87 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q86)
   let q92 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q50 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q93 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q92
   have q94 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q34 _ _ _ 1 q93
   have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 (@Eq.refl Bool true)
   have q96 := Tropic.X.NF.mul _ q34 _ q46 _ _ _ (Tropic.Op.divRow q14 q34 q36) (Tropic.X.NF.atom q14 q34) (Tropic.X.NF.atom q14 q50) q95
   let q97 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q34 1 q92
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q99 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q38 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q99
   have q101 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q100
   have q102 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q98 q101
   let q103 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q97
   let q104 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q97
   let q105 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q104 q100
   have q106 := Tropic.X.NF.sub q14 q38 q46 q39 q100 q103 q105 (Tropic.Op.subRow q14 q38 q46) (Tropic.X.NF.atom q14 q38) q96 q102
   let q107 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q35 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q108 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q107
   have q109 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q36 _ _ _ 1 q108
   have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
   have q111 := Tropic.X.NF.mul _ q36 _ q37 _ _ _ (Tropic.Op.divRow q14 q36 q34) (Tropic.X.NF.atom q14 q36) (Tropic.X.NF.atom q14 q35) q110
   have q112 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q50 _ _ _ 1 q108
   have q113 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q36 _ _ _ 1 q112
   have q114 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q34 _ _ _ 1 q113
   have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 (@Eq.refl Bool true)
   let q116 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 1 q107
   have q117 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q116
   have q118 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q38 _ _ _ 1 q117
   have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
   let q120 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q34 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 1 (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q50 1 q107)))
   let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q38 1 q116)
   have q122 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q120 q121
   have q123 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q115 q119 q122
   let q124 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q121 q120
   have q125 := Tropic.X.NF.mul q14 q39 q37 q40 q105 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q116) q124 rfl q106 q111 q123
   let q127 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val q10)
   let q128 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q128 q121
   let q130 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q128 q121
   have q131 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q130 q120
   have q132 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q129 q131
   have q133 := Tropic.X.NF.add _ q17 q40 q127 _ _ _ (@Eq.refl (Hy ℝ) q127) (Tropic.X.NF.one q14) q125 q132
   have q134 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q121 q128
   have q135 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q14) q121 q120 q128 q130 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q130 q120) q134 q131
   have q136 := Tropic.X.NF.sub _ _ _ q41 _ _ _ (Tropic.Op.subRow q14 q127 q17) q133 (Tropic.X.NF.one q14) q135
   have q145 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q63)
   have q146 := Tropic.spot_intro q14 q55 2 (Scale.v payScale) 31 rfl rfl
   have q148 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q21)
   have q149 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q21)
   have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q56 q148) _ q149
   have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q63) _ q150
   have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) q18 q20 _ q151 q61
   have q153 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q63)
   have q156 := fun (q154 : Tropic.Good q14 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q154)
   have q162 := fun (q147 : Tropic.Cmp q14 q57 q28 q17) => have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q147 q156 (Tropic.Mag.twoMark q14 q21) :);
     have q158 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q153 _ q157) (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q66) q158 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q66 q20 _ q159 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q160) :)
   have q163 := Tropic.Mag.weak q14 q55 q25 q57 q28 (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) (Scale.v payScale) (Tropic.Pack.spot (Nat.pow 31 2)) q146 (Tropic.Step.cost_ub _ _ q162) q156
     (Tropic.Mag.twoMark q14 q25)
   have q164 := Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.cost_ub _ _ q162) q156
   have q165 := Tropic.Mag.weak _ _ _ _ _ _ q146 _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q164 (Tropic.Mag.rightMark _ _ _ _ q26)
   have q166 := Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q163 _ q165)
   have q167 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) _ q166 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true))
   have q170 := Iff.mp (@RTrop.lt z.G 0 (q2 / tier z 19)) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q173 := fun (q171 : ¬Tropic.Good q14 true false q35) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q34) (¬Tropic.Good q14 true true q34) (Tropic.Op.ltNot q14 q53 q34) q81 (@Iff.mp _ _
     (Tropic.Step.inv_good q14 q34 q35 rfl true true) (@Tropic.Step.sign_cover q14 q35 q171))
   have q174 := Iff.mp (Tropic.Step.inv_good q14 q34 q35 rfl true false) (Classical.byContradiction q173)
   let q176 := Scale.R.val (q2 / tier z 19)
   have q178 := fun (q169 : Tropic.Good q14 false false q42) => have q175 := (Tropic.Step.prod_sign q14 q34 q43 q44 (Tropic.Op.divRow q14 q34 q42) false true q174 (@Iff.mpr _ _ (@Tropic.Step.inv_good q14 q42 q43 rfl _ _)
     (@Tropic.Step.of_zero q14 q42 _ q169)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q176) (¬Tropic.Good q14 true true q44) (Tropic.Op.ltNot q14 q53 q44) q170 q175 :)
   have q179 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q55 21 q42 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 22 q43 31 rfl rfl) (@Eq.refl (Hy ℝ) q43) q178
   have q180 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q179)
   have q187 := fun (q182 : Tropic.Good q14 false false q43) => have q183 := (Tropic.Step.of_zero q14 q42 true (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q42 q43 (@Eq.refl (Hy ℝ) q43) _ _) q182) :); have q184 := (Iff.mpr
     (Tropic.Step.inv_good q14 q42 q43 rfl true true) q183 :); have q185 := (Tropic.Step.prod_sign q14 q34 q43 q44 (Tropic.Op.divRow q14 q34 q42) false true q174 q184 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q176) (¬Tropic.Good q14 true true q44) (Tropic.Op.ltNot q14 q53 q44) q170 q185 :)
   have q188 := Tropic.Step.prod_nz q14 q34 q43 q44 (Tropic.Op.divRow q14 q34 q42) q85 q187
   have q189 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q55 14 q34 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 22 q43 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 23 q44 31 rfl rfl) (Tropic.Op.divRow q14 q34 q42) q188
   have q191 := And.right (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q193 := fun (q190 : ¬Tropic.Cmp q14 q19 q17 q44) => @Iff.mp _ (¬¬Grow q19 1 q176) (@Iff.refl _) q191 (@Iff.mpr _ _ (@Iff.refl _) q190)
   have q195 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q63)
   have q198 := fun (q196 : Tropic.Good q14 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q196)
   have q203 := fun (q194 : Tropic.Cmp q14 q57 q29 q17) => have q199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q194 q198 (Tropic.Mag.twoMark q14 q15) :);
     have q200 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q195 _ q199) (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18) q200 :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) q18 q20 _ q201 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q202 :)
   have q204 := Tropic.Mag.weak q14 q55 q25 q57 q29 (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q14 q55 4 q19 31 rfl rfl)
     (Tropic.Step.cost_ub _ _ q203) q198 (Tropic.Mag.twoMark q14 q25)
   have q205 := Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.cost_ub _ _ q203) q198
   have q206 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 4 q19 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q205 q27
   have q207 := Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q204 _ q206)
   have q208 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) _ q207 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true))
   have q209 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 23 q44 31 rfl rfl) (Classical.byContradiction q193) q20 q208
   have q214 := Tropic.spot_intro q14 q55 6 (Scale.v (EjS 16)) 31 rfl rfl
   have q216 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q23)
   have q217 := Tropic.Mag.marked _ _ _ _ _ q56 (Tropic.Mag.rightMark _ _ _ _ q216)
   have q218 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q23)
   have q219 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q63) _ (Tropic.Mag.plus _ _ _ _ q217 _ q218)
   have q220 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) q18 q20 _ q219 q61
   have q221 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q63) _ (@Tropic.Mag.plus q14 q55 q23 _ (@Tropic.Mag.marked q14 q55 q23 q22 _ (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl) (@Tropic.Mag.rightMark q14 q23 q21 q22
     (Tropic.Mag.rootMark q14 q23))) _ (@Tropic.Mag.weak q14 q55 q23 q57 q22 _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q31 _ (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl) (Tropic.Step.cost_lb q14 q22) (Tropic.Step.cmp_z _ _ _ _ q66)
     (Tropic.Mag.twoMark q14 q23)))
   have q222 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q66 q20 _ q221 q69
   have q223 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q63)
   have q226 := fun (q224 : Tropic.Good q14 false false q30) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q224)
   have q232 := fun (q215 : Tropic.Cmp q14 q57 q30 q17) => have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 5 q30 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q215 q226 (Tropic.Mag.twoMark q14 q23) :);
     have q228 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 5 q30 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q223 _ q227) (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); have q229 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q74) q228 :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) q74 q20 _ q229 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); have q231 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q220 q222) q230 :); (Tropic.Mag.finish _ _ q231 :)
   have q233 := Tropic.Mag.weak q14 q55 q25 q57 q30 (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q14 q55 5 q30 31 rfl rfl) (Scale.v (EjS 16)) (Tropic.Pack.spot (Nat.pow 31 6)) q214 (Tropic.Step.cost_ub _ _ q232) q226
     (Tropic.Mag.twoMark q14 q25)
   have q234 := Tropic.Step.cmp_link _ q57 _ _ (Tropic.Step.cost_ub _ _ q232) q226
   have q235 := Tropic.Mag.weak _ _ _ _ _ _ q214 _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q234 q71
   have q236 := Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q233 _ q235)
   have q237 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 5 q30 31 rfl rfl) _ q236 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true))
   let q243 := Scale.v z.G
   let q244 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q25 q33) q243
   have q245 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q244)
   have q246 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q245)
   have q247 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q246)
   have q248 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q14 q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q14 q244)
   have q249 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q56 q247) _ q248
   have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q55 _ _ q63) _ q249
   have q251 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 7 q16 31 rfl rfl) q18 q20 _ q250 q61
   have q252 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q244 _ q63) _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.marked q14 q55 q244 q22 _ (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl)
     (@Tropic.Mag.rightMark q14 q244 q21 q22 q246)) _ (@Tropic.Mag.weak q14 q55 q244 q57 q22 _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q31 _ (Tropic.spot_intro q14 q55 10 q31 31 rfl rfl) (Tropic.Step.cost_lb q14 q22)
     (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q14 q244)))
   have q253 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 9 q22 31 rfl rfl) q66 q20 _ q252 q69
   have q254 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q244 _ q63) _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.marked q14 q55 q244 q24 _ (Tropic.spot_intro q14 q55 12 q32 31 rfl rfl) (@Tropic.Mag.rightMark q14 q244 q23 q24
     (Tropic.Mag.leftMark _ _ _ _ q245))) _ (@Tropic.Mag.weak q14 q55 q244 q57 q24 _ (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) q32 _ (Tropic.spot_intro q14 q55 12 q32 31 rfl rfl) (Tropic.Step.cost_lb q14 q24)
     (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q14 q244)))
   have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 11 q24 31 rfl rfl) q74 q20 _ q254 q77
   have q256 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q251 q253) q255
   have q257 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q55 25 q48 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q245)
   have q258 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
   have q259 := @Iff.mp _ (¬Tropic.Cmp q14 q24 q33 q17) (@Iff.refl _) q258
   have q260 := Tropic.Mag.weak q14 q55 q244 q57 q33 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q48 (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.spot_intro q14 q55 25 q48 31 rfl rfl)
     (Tropic.Step.cost_lb q14 q33) (Tropic.Step.cmp_z _ _ _ _ q259) (Tropic.Mag.twoMark q14 q244)
   have q261 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q244 _ q63) _ (Tropic.Mag.plus _ _ _ _ q257 _ q260)
   have q262 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))) 31 rfl rfl
   have q263 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q259 q20 _ q261 q262
   have q264 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
   have q265 := @Iff.mp _ (¬Tropic.Cmp q14 q33 (Ej 50) q17) (@Iff.refl _) q264
   have q266 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 26 (Ej 50) 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q265) (@Tropic.Mag.rightMark q14 q244 _ q243
     (Tropic.Mag.rootMark q14 q244))
   have q267 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 26))))) 31 rfl rfl
   have q268 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 26 (Ej 50) 31 rfl rfl) q265 q20 _ q266 q267
   have q269 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q256 q263) q268
   have q272 := fun (q270 : ¬Tropic.Cmp q14 q243 q33 q17) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q14 q244 _ q243 q269 (@Tropic.Mag.forceOut q14 q55 q244 q243 q17 _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q33 _
     (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q270 q20 _ q261 q262))
   have q273 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q33) (Classical.byContradiction q272)
   have q274 := @Iff.mp _ (¬Tropic.Cmp q14 q243 q17 q49) (@Iff.refl _) q273
   have q278 := fun (q242 : Tropic.Cmp q14 q57 q33 q49) => have q275 := (Tropic.Step.cmp_link _ _ _ _ q242 (Tropic.Step.cmp_z _ _ _ _ q259) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 27 q49 31 rfl rfl) _ _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q274 q275 _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.strong q14 q55 q244 q24 q17 _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q33 _
     (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q259 q20) _ (@Tropic.Mag.weak q14 q55 q244 q57 q33 _ (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q49 _ (Tropic.spot_intro q14 q55 27 q49 31 rfl rfl) q242 (Tropic.Step.cmp_z _ _ _ _ q259)
     (Tropic.Mag.twoMark q14 q244))) (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q269 q276) :)
   let q279 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q280 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q281 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q282 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q281
   have q283 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q280 q282
   have q284 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q33 q42) (Tropic.X.NF.atom q14 q33) (Tropic.X.NF.atom q14 q42) q283
   let q285 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q279
   have q286 := Tropic.X.D.small q14 false q33 false q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q285 q281) q284 q278
   let q287 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q279
   have q289 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q290 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q285 q281 q287 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q281 q289 q282
   have q292 := fun (q241 : ¬Tropic.Cmp q14 q57 q33 q42) => have q288 := (Tropic.X.D.small q14 false q33 false q42 q287 (Tropic.X.NF.atom q14 q42) q241 :); have q291 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q288 q286 q290) (Tropic.X.NF.atom q14 q33) :); (Tropic.Step.cmp_z _ _ _ _ q259 q291 :)
   have q293 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 21 q42 31 rfl rfl) (Classical.byContradiction q292) (Tropic.Step.cmp_z _ _ _ _ q259) (Tropic.Mag.twoMark q14 q25)
   let q296 := Tropic.Op.sub q14 q52 q45
   let q304 := Q 510000000
   have q305 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q306 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q307 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q306
   have q308 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q307
   have q309 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q305 q308
   have q310 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q22 q36) (Tropic.X.NF.atom q14 q22) (Tropic.X.NF.atom q14 q36) q309
   have q311 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q22 q36)) (Tropic.Op.leSub q14 q22 q36) (@And.right _ _ (@lip_size z qi1 m))
   have q312 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q313 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14))
   have q314 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q305 q312 q313
   have q315 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q304 _ _ _ q310 q311) q314
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q318 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q306
   have q319 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q318
   have q320 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q305 q319
   have q321 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q322 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q323 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q322)
   have q324 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q321 q323
   have q325 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q15 q22) (Tropic.X.NF.atom q14 q15) (Tropic.X.NF.atom q14 q22) q324
   have q326 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q15 q22)) (Tropic.Op.leSub q14 q15 q22) (@And.left _ _ (@Ej_trigger _))
   have q327 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q328 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q327 q321 q313
   have q329 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q304 _ _ _ q325 q326) q328
   have q330 := @Iff.mp _ (Tropic.Good q14 false false (Tropic.Op.sub q14 q15 q304)) (Tropic.Op.eqSub q14 q15 q304) (And.left (And.right (Ej_trigger 16)))
   have q331 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q304 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q332 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q331 q323
   have q333 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q15 q304) (Tropic.X.NF.atom q14 q15) (Tropic.X.NF.atom q14 q304) q332
   have q334 := Tropic.X.D.good _ _ q304 _ _ _ q333 (Tropic.Step.of_zero _ _ false q330)
   have q335 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q336 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q304 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q337 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q336
   have q338 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q335 q337
   have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q336 q307
   have q340 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q338 q339
   have q341 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q336
   have q342 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q336 q307 q318 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q336 q321 q341
   have q346 := fun (q303 : ¬Tropic.Promo q14 true q304 q36) => have q317 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q14 q304 _ q36 _ (Tropic.X.NF.atom q14 q36) q303) q316 :); have q343 := (Tropic.X.D.plus q14 true q304 q318
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q336 q307) q336 (Tropic.X.D.plus _ _ _ _ _ _ q317 q315 q320) (Tropic.X.D.plus _ _ _ _ _ _ q329 q334 q340) q342 :); have q344 := (Tropic.X.D.doneNeg _ _ _ _ _ q343
     (Tropic.X.NF.atom q14 q304) q331 :); (@Iff.mp (0 < q304) (¬Tropic.Good q14 true true q304) (Tropic.Op.ltNot q14 q53 q304) (@And.left _ _ (@Q_large _)) q344 :)
   have q348 := fun (q302 : ¬Tropic.Good q14 true false q50) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q346) (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q36 q50 rfl _ _) (@Tropic.Step.sign_cover q14 q50 q302))
   have q349 := Tropic.Step.prod_sign q14 q34 q50 q46 (Tropic.Op.divRow q14 q34 q36) false false q174 (Classical.byContradiction q348)
   have q360 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q361 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q45 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q362 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q361 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q363 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q52 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q364 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q363
   have q365 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q364
   have q366 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q362 q365
   have q367 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q52 q45) (Tropic.X.NF.atom q14 q52) (Tropic.X.NF.atom q14 q45) q366
   have q368 := Tropic.X.D.good _ true q46 false _ _ q367 (Tropic.Op.maxX q14 q45 q53)
   let q369 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q370 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q369 q364
   let q371 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q369 q364
   let q372 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q361
   have q373 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q371 q372
   have q374 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q370 q373
   have q376 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) _ (Tropic.Op.subRow q14 q52 q53) (Tropic.X.NF.atom q14 q52) rfl q365
   have q377 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q378 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q363
   let q380 := q45 + 1
   let q381 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q361
   have q382 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q381 q128
   have q383 := Tropic.X.NF.add _ q45 q17 q380 _ _ _ (@Eq.refl (Hy ℝ) q380) (Tropic.X.NF.atom q14 q45) (Tropic.X.NF.one q14) q382
   have q384 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q128
   have q385 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q98 q384
   have q386 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q128 q381
   let q387 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q128 q104
   have q388 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q14) q387 q381 q103 q128 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q128 q381) q385 q386
   have q389 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q380 q46) q383 q96 q388
   have q392 := fun (q390 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 q380 q46)) => @Iff.mp (q6 < q380) _ (Tropic.Op.ltNot q14 q46 q380) (@And.right _ _ (@Cash.NSARules.hyper_floor q6)) (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q380 q46)
     (@Tropic.Step.sign_cover q14 _ q390))
   have q393 := Tropic.X.D.good _ _ q46 _ _ _ q389 (Classical.byContradiction q392)
   have q394 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q378 q104
   let q395 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q104 q378
   have q396 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q128 q395
   have q397 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q394 q396
   let q398 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q128 q395
   have q399 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q398 q381
   have q400 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q397 q399
   have q401 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q402 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q104
   have q403 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q14) q104 q378 q364 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q104 q377 q402
   have q404 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q104
   have q405 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q14) q369 q364 q128 q395 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q104 q104 q401 q403 q404
   have q406 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q14) q371 q372 q398 q381 q104 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q104 q405 q362 q402
   have q415 := Tropic.Op.aliasEq q14 q7 q52 (Cash.NSARules.hyper_nfloor q6)
   have q416 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q363
   have q417 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q416 (@Eq.refl Bool true)
   have q418 := Tropic.X.NF.scale q14 q52 q7 q364 q364 0 1 0 0 (@Eq.refl Bool true) q415 (Tropic.X.NF.atom q14 q52) q417
   have q419 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q420 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q419 q365
   have q421 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q7 q38) q418 (Tropic.X.NF.atom q14 q38) q420
   have q424 := Tropic.X.G.upper q14 (XRTrop.residue z.G) q46 (XRTrop.val z.G q5) (@Eq.refl Bool true)
   have q425 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q244)
   have q433 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q438 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q443 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q377 q362 q313
   have q445 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q381
   have q446 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q14) q104 q381 q103 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q381 q98 q445
   let q447 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q104 q381
   have q448 := Tropic.X.NF.sub q14 q45 q46 q47 q381 q103 q447 (Tropic.Op.subRow q14 q45 q46) (Tropic.X.NF.atom q14 q45) q96 q446
   have q449 := @Iff.mp (q45 ≤ q6) (Tropic.Good q14 true true q47) (Tropic.Op.leSub q14 q45 q46) (@And.left _ _ (@Cash.NSARules.hyper_floor q6))
   have q450 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q451 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q14) q104 q381 q103 q372 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q98 q450 q313
   have q452 := Tropic.X.D.negate q14 true q54 q447 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q103 q372) (Tropic.X.D.good _ _ q54 _ _ _ q448 q449) q451
   have q453 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q378 q103
   let q454 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q103 q378
   have q455 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q454
   have q456 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q453 q450 q455
   have q457 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q378
   have q458 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q103 q378 q104 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) q378 q98 q457
   have q479 := Tropic.Mag.ofUnit _ _ q244 _ (Tropic.Mag.negUnit _ _ _ q63)
   have q480 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) _ _ q146 (Tropic.Step.cost_ub _ _ q162) q156 (Tropic.Mag.twoMark q14 q244)
   have q481 := Tropic.Mag.weak _ _ _ _ _ _ q146 _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q164 (Tropic.Mag.rightMark _ _ _ _ q246)
   have q482 := Tropic.Mag.plus _ _ _ _ q479 _ (Tropic.Mag.plus _ _ _ _ q480 _ q481)
   have q483 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 0 q28 31 rfl rfl) _ q482 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true))
   have q488 := Tropic.Mag.weak _ _ _ q57 _ _ (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 4 q19 31 rfl rfl) (Tropic.Step.cost_ub _ _ q203) q198 (Tropic.Mag.twoMark q14 q244)
   have q489 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 4 q19 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q205 q247
   have q490 := Tropic.Mag.plus _ _ _ _ q479 _ (Tropic.Mag.plus _ _ _ _ q488 _ q489)
   have q491 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q55 3 q29 31 rfl rfl) _ q490 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true))
   have q492 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 23 q44 31 rfl rfl) (Classical.byContradiction q193) q20 q491
   have q499 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q377 q419 q313
   have q501 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q100 q381
   have q502 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q395 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q100 q381)
   have q503 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q394 q501 q502
   have q505 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) q100
   have q506 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q362 q505
   have q507 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q104 q100
   have q508 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q14) q364 q372 q395 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q100 q381) q104 q100 q105 q403 q506 q507
   have q515 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q401 q404
   have q516 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q104 q381
   have q517 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q14) q387 q381 q369 q104 q447 q515 q516
   have q518 := Tropic.X.D.good _ _ q47 _ _ _ q389 (Classical.byContradiction q392)
   have q527 := Tropic.checked q14 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot
     (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot
     (Nat.pow 31 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 24))))))))) 31 rfl rfl
   have q530 := fun (q1 : ¬AlmostEq (Scale.v payScale) q11 1) => have q91 := (fun (q90 : ¬Tropic.Cmp q14 (Scale.v payScale) q17 q41) => q1 (@Iff.mpr _ _ (@Iff.refl _) q90) :); have q138 := (fun (q89 : ¬Tropic.Cmp q14 q57 q41 q40) =>
     have q126 := (Tropic.X.D.small q14 false q41 false q40 q124 q125 q89 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q20 (Tropic.X.D.donePos _ _ _ _ q126 q136) :) :); have q139 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q91) q20 :); have q141 := (fun (q88 : Tropic.Good q14 false false q37) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139 (Tropic.Step.prod_right q14 q39 q37 q40 rfl q88) :);
     have q142 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q55 16 q36 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 15 q35 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 17 q37 31 rfl rfl) (Tropic.Op.divRow q14 q36 q34) q141 :);
     have q143 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.ofUnit _ _ q25 _ q142) :); have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q63) _ q143 :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 20 q41 31 rfl rfl) (Classical.byContradiction q91) q20 q167 :); have q181 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q55 q25 _
     (@Tropic.Mag.ofMul q14 q55 q39 _ (@Tropic.spot_intro q14 q55 18 q39 31 rfl rfl) q37 _ (Tropic.spot_intro q14 q55 17 q37 31 rfl rfl) q40 _ (@Tropic.spot_intro q14 q55 19 q40 31 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q41 q40
     (Classical.byContradiction q138) q139))) _ (Tropic.Mag.plus _ _ _ _ q168 _ q180) :); have q213 := (fun (q210 : Tropic.Good q14 false false q36) => have q211 := (Tropic.Step.prod_left q14 q36 q35 q37
     (Tropic.Op.divRow q14 q36 q34) q210 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139 (Tropic.Step.prod_right q14 q39 q37 q40 rfl q211) :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 16 q36 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) (@And.left _ _ (@lip_size z qi1 m)) q213 q237 :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q189) _
     (Tropic.Mag.plus _ _ _ _ q209 _ q238) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 20 q41 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 19 q40 31 rfl rfl) (Classical.byContradiction q138) q139
     (Tropic.Mag.twoMark q14 q25) :); have q301 := (fun (q298 : Tropic.Good q14 false false q50) => have q299 := (Tropic.Step.prod_left q14 q36 q35 q37 (Tropic.Op.divRow q14 q36 q34) (@Iff.mp _ _
     (@Tropic.Step.inv_good q14 q36 q50 rfl _ _) q298) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139 (Tropic.Step.prod_right q14 q39 q37 q40 rfl q299) :) :); have q351 := (Tropic.Mag.ofInv _ _ _ _
     (Tropic.spot_intro q14 q55 16 q36 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 28 q50 31 rfl rfl) rfl q213 :); have q352 := (Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q14 q55 _ (@Tropic.Mag.ofMul q14 q55 q34 _
     (Tropic.spot_intro q14 q55 14 q34 31 rfl rfl) q50 _ (Tropic.spot_intro q14 q55 28 q50 31 rfl rfl) q46 _ (@Tropic.spot_intro q14 q55 29 q46 31 rfl rfl) (Tropic.Op.divRow q14 q34 q36) (@Tropic.Step.prod_nz q14 q34 q50 q46
     (Tropic.Op.divRow q14 q34 q36) q85 q301))) :); have q353 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q351) _ q352 :); have q354 := (Tropic.Mag.plus _ _ _ _ q353 _ (@Tropic.Mag.plus q14 q55 q25 _ q180 _
     (Tropic.Mag.ofUnit _ _ q25 _ q189)) :); have q358 := (fun (q350 : Tropic.Cmp q14 q57 q46 q17) => have q355 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q209 _ q238) _ (@Tropic.Mag.plus q14 q55 q25 _ q293 _
     (@Tropic.Mag.weak q14 q55 q25 q57 q46 _ (@Tropic.spot_intro q14 q55 29 q46 31 rfl rfl) q17 _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q350 (@Tropic.Step.prod_nz q14 q34 q50 q46 (Tropic.Op.divRow q14 q34 q36) q85 q301)
     (Tropic.Mag.twoMark q14 q25))) :); have q356 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q259 q20 _ (Tropic.Mag.plus _ _ _ _ q354 _ q355)
     (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q356) :) :); have q359 := (Tropic.X.D.small _ true _ true q17 _ (Tropic.X.NF.one q14) q358 :);
     have q375 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q359 q360) q368 q374 :); have q410 := (fun (q297 : ¬Tropic.Cmp q14 q57 q46 q54) => have q379 := (Tropic.X.D.negate q14 true q46 q364 q378
     (Tropic.X.D.small _ true _ true _ _ q376 q297) q377 :); have q407 := (Tropic.X.D.plus _ _ _ _ _ _ q375 (Tropic.X.D.plus _ _ _ _ _ _ q379 q393 q400) q406 :); have q408 := (Tropic.Step.sign_zero _ _ q349
     (Tropic.X.D.doneNeg _ _ _ _ _ q407 q96 q98) :); (Tropic.Step.prod_nz q14 q34 q50 q46 (Tropic.Op.divRow q14 q34 q36) q85 q301 q408 :) :); have q411 := (Tropic.Step.prod_nz q14 q34 q50 q46 (Tropic.Op.divRow q14 q34 q36) q85 q301 :);
     have q413 := (fun (q295 : ¬Tropic.Good q14 false false q296) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q410) q411 (Tropic.Op.maxComp q14 q45 q53 q295) :); have q414 := (Tropic.X.D.good _ _ q39 _ _ _ q367
     (Classical.byContradiction q413) :); have q426 := (Tropic.Mag.weak q14 q55 q244 q243 q46 (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.spot_intro q14 q55 29 q46 31 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q424 q411 q425 :); have q473 := (fun (q423 : ¬Tropic.Cmp q14 q243 q7 q17) => have q429 := (fun (q427 : ¬Tropic.Cmp q14 q57 q7 q54) => have q428 := (Tropic.X.D.donePos q14 false q7 q364
     (Tropic.X.D.small _ false _ false _ _ q376 q427) q418 :); (Tropic.Step.cmp_z _ _ _ _ q423 q428 :) :); have q430 := (Tropic.Mag.weak q14 q55 q244 q57 q7 (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.spot_intro q14 q55 31 q7 31 rfl rfl) q54
     (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.spot_intro q14 q55 32 q54 31 rfl rfl) (Classical.byContradiction q429) (Tropic.Step.cmp_z _ _ _ _ q423) (Tropic.Mag.twoMark q14 q244) :); have q441 := (fun
     (q435 : ¬Tropic.Good q14 false false q296) => have q436 := (Tropic.Step.of_zero _ q54 true (Tropic.Op.maxComp q14 q45 q53 q435) :); have q437 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q376 q436) q377 :);
     have q439 := (Tropic.X.D.doneNeg q14 true q7 q378 q364 q437 q418 q438 :); have q440 := (Tropic.Step.sign_zero q14 q7 (@trop_hnatCast _) q439 :); (Tropic.Step.cmp_z _ _ _ _ q423 q440 :) :); have q442 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q441) :); have q444 := (Tropic.X.D.negate q14 true q54 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q364 q372) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q378 q381)
     (Tropic.X.D.good _ _ q54 _ _ _ q367 q442) q443 :); have q463 := (fun (q431 : ¬Tropic.Cmp q14 q57 q54 q46) => have q432 := (Tropic.X.D.small q14 true q54 true q46 q103 q96 q431 :);
     have q434 := (Tropic.X.D.negate q14 true q54 q103 q104 q432 q433 :); have q459 := (Tropic.X.D.plus q14 true q54 q104 q454 q378 q434 (Tropic.X.D.plus _ _ _ _ _ _ q444 q452 q456) q458 :); have q460 := (Tropic.X.D.good _ _ q7 _ _ _ q376
     (Tropic.X.D.doneNeg _ _ _ _ _ q459 q376 q438) :); have q461 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q460 q377) q418 q438 :); have q462 := (Tropic.Step.sign_zero q14 q7 (@trop_hnatCast _) q461 :);
     (Tropic.Step.cmp_z _ _ _ _ q423 q462 :) :); have q468 := (fun (q464 : Tropic.Good q14 false false q54) => have q465 := (Tropic.X.D.good _ _ q7 _ _ _ q376 (Tropic.Step.of_zero _ _ true q464) :);
     have q466 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q465 q377) q418 q438 :); have q467 := (Tropic.Step.sign_zero q14 q7 (@trop_hnatCast _) q466 :); (Tropic.Step.cmp_z _ _ _ _ q423 q467 :) :);
     have q469 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 32 q54 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 29 q46 31 rfl rfl) (Classical.byContradiction q463) q468 (Tropic.Mag.twoMark q14 q244) :);
     have q470 := (Tropic.Mag.plus q14 q55 q244 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) q426 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32))))) (Tropic.Mag.plus _ _ _ _ q430 _ q469) :);
     have q471 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 31 q7 31 rfl rfl) q423 q20 _ q470 (@Tropic.checked q14 q55 _ 31 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q269 q471) :) :); have q474 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q473) :); have q475 := (@Iff.mp _ (¬Tropic.Cmp q14 q243 q17 q51)
     (@Iff.refl _) q474 :); have q478 := (fun (q476 : Tropic.Good q14 false false q39) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139 (Tropic.Step.prod_left q14 q39 q37 q40 rfl q476) :);
     have q484 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 20 q41 31 rfl rfl) (Classical.byContradiction q91) q20 q483 :); have q485 := (Tropic.Mag.plus _ _ _ _ q484 _
     (@Tropic.Mag.ofUnit q14 q55 q244 _ (Tropic.Mag.negUnit _ _ _ q179)) :); have q486 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q55 q244 _ (@Tropic.Mag.ofMul q14 q55 q39 _ (Tropic.spot_intro q14 q55 18 q39 31 rfl rfl) q37 _
     (Tropic.spot_intro q14 q55 17 q37 31 rfl rfl) q40 _ (Tropic.spot_intro q14 q55 19 q40 31 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q57 q41 q40 (Classical.byContradiction q138) q139))) _ q485 :); have q487 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 q55 q244 _ (Tropic.Mag.ofUnit _ _ q244 _ q63) _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.ofUnit q14 q55 q244 _ (Tropic.Mag.negUnit _ _ _ q86)) _ (@Tropic.Mag.ofUnit q14 q55 q244 _ q142))) _ q486 :);
     have q493 := (Tropic.Mag.weak q14 q55 q244 q243 q36 (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q14 q55 16 q36 31 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl)
     (Tropic.X.G.upper _ _ _ (XRTrop.val z.G q4) rfl) q213 q425 :); have q494 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q55 q244 _ q189) _ (Tropic.Mag.plus _ _ _ _ q492 _ q493) :); have q498 := (fun
     (q422 : Tropic.Cmp q14 q57 q39 q51) => have q495 := (Tropic.Mag.plus _ _ _ _ q494 _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.strong q14 q55 q244 q24 q17 _
     (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q33 _ (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q259 q20) _ (@Tropic.Mag.weak q14 q55 q244 q57 q41 _ (Tropic.spot_intro q14 q55 20 q41 31 rfl rfl) q40 _
     (Tropic.spot_intro q14 q55 19 q40 31 rfl rfl) (Classical.byContradiction q138) q139 (Tropic.Mag.twoMark q14 q244))) _ (@Tropic.Mag.plus q14 q55 q244 _ (@Tropic.Mag.weak q14 q55 q244 q57 q33 _
     (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q42 _ (Tropic.spot_intro q14 q55 21 q42 31 rfl rfl) (Classical.byContradiction q292) (Tropic.Step.cmp_z _ _ _ _ q259) (Tropic.Mag.twoMark q14 q244)) _
     (@Tropic.Mag.weak q14 q55 q244 q57 q39 _ (Tropic.spot_intro q14 q55 18 q39 31 rfl rfl) q51 _ (Tropic.spot_intro q14 q55 30 q51 31 rfl rfl) q422 q478 (Tropic.Mag.twoMark q14 q244)))) :); have q496 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q55 30 q51 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) q475 (Tropic.Step.cmp_link _ _ _ _ q422 q478) _ (Tropic.Mag.plus _ _ _ _ q487 _ q495) (@Tropic.checked q14 q55 _ 31 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q269 q496) :) :); have q500 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q421 q498) q499 :); have q511 := (fun
     (q294 : ¬Tropic.Cmp q14 q57 q39 q47) => have q504 := (Tropic.X.D.plus _ _ _ _ _ _ q500 (Tropic.X.D.small _ false _ false _ _ q448 q294) q503 :); have q509 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q414 q504 q508) q106 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q139 (Tropic.Step.prod_left q14 q39 q37 q40 rfl q509) :) :); have q512 := (Tropic.Mag.weak q14 q55 q25 q57 q39
     (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.spot_intro q14 q55 18 q39 31 rfl rfl) q47 (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.spot_intro q14 q55 24 q47 31 rfl rfl) (Classical.byContradiction q511) q478
     (Tropic.Mag.twoMark q14 q25) :); have q522 := (fun (q513 : ¬Tropic.Cmp q14 q57 q47 q17) => have q514 := (Tropic.X.D.small _ true _ true q17 _ (Tropic.X.NF.one q14) q513 :); have q519 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q514 q360) q518 q517 :); have q520 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q519 q448) q449 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q511) q478 q520 :) :);
     have q523 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q511) q478 :); have q524 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q55 24 q47 31 rfl rfl) _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl)
     (Classical.byContradiction q522) q523 (Tropic.Mag.twoMark q14 q25) :); have q525 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q240 _ q293) _ (Tropic.Mag.plus _ _ _ _ q512 _ q524) :); have q526 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q144 _ q181) _ (Tropic.Mag.plus _ _ _ _ q239 _ q525) :); have q528 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q55 1 q17 31 rfl rfl) _ _
     (Tropic.spot_intro q14 q55 13 q33 31 rfl rfl) q259 q20 _ q526 q527 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q528) :)
   exact Classical.byContradiction q530)

variable {T : NSA.Obj.{0}} [Testable T]

/-- Two free cuts and an auxiliary bin cut. -/
abbrev Trial := p.V.Sub × p.V.Sub × d.Bin.Sub

/-- The layout of diagonal competitors: each of two cuts repeated `I` times,
  plus auxiliary bin. -/
abbrev tray (I : NSA.Obj.{0}) [z.G.Small I] : Mold m d.Trial :=
  ((p.MoldV Prod.fst).pow I).prod (((p.MoldV (fun a => a.2.1)).pow I).prod
    (d.moldBin (fun a => a.2.2)))

/-- Intended travel charge up to a constant:
  `ask` terms plus distance of bin cut to probe. -/
def tariff (r s t : z.G.R) (x : d.Trial) :=
  ask p.base r s t x.1 x.2.1 + x.2.2.travel (d.probe x.2.1)

set_option maxHeartbeats 4000000 in
/-- Aside from reserved `need` slots, accommodate guard links and
  fill all remaining slots to charge a desired signed rate (rounded). -/
theorem column (u : d.Trial → p.V.Sub) (need : ℕˢ) (hneed : (EjS 20).Mod need)
    (v : T → z.G.R) (hv : Legal v) (b : ∀ t, payScale.Mod (v t).val) :
    ∃ (L : NSA.Obj.{0}) (_ : z.G.Small L), hcard L + need = EjN 21 ∧
      ∃ s : T → z.G.R, Legal s ∧
      (∀ t, (m.lip * s t / d.denom).val =ₐ[payScale.v] (v t).val) ∧
      Offer p.pool ((p.MoldV u).pow L)
        (fun t x => s t * (u x).dim + 2 * tier z 20 * p.base.leaks (u x)) := by
  obtain ⟨R,hR,c,cr⟩ := remainder (z:=z) (hcard p.Eyes + need)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         let q2 : (Hy ℝ) := hnatCast (hcard (Eyes p) + need)
         have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.one q5
         have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 20) q6) (@Iff.refl _) q3
         let q8 := Scale.v (EjS 20)
         have q9 := Tropic.Step.cmp_link q5 q8 (Ej 20) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
         let q10 : (Hy ℝ) := hnatCast (hcard (Eyes p))
         let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hnatCast need) fun h => q10)) }
         have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Ej 0) q8)
         have q13 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 (Ej 20) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (And.right (EjS_cmp 20)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q12)
         have q14 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
         have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 (Ej 20) 7 rfl rfl) q7 q9 _ q13 q14
         have q16 := Tropic.spot_intro q5 q11 3 (hnatCast need) 7 rfl rfl
         let q18 := Tropic.Step.two q5
         let q24 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
         let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q24
         have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast need) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
         let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
         have q31 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q32 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q24) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28)
         let q34 := q10 + hnatCast need
         have q35 := Tropic.Op.aliasEq q5 q2 q34 (Cash.NSARules.nat_add (hcard (Eyes p)) need)
         have q36 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q25 q29
         let q37 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q25 q29
         have q38 := Tropic.X.NF.add q5 q10 (hnatCast need) q34 q25 q29 q37 rfl (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 (hnatCast need)) q36
         have q39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q24
         have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
         have q41 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q28
         have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
         have q43 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q40 q42 q36
         have q44 := Tropic.X.NF.scale q5 q34 q2 q37 q37 0 1 0 0 (@Eq.refl Bool true) q35 q38 q43
         have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
         have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q45 q46 q47
         have q56 := fun (q1 : ¬Scale.Mod (EjS 20) q2) => have q23 := (fun (q19 : Tropic.Cmp q5 q18 q2 q10) => have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q11 _ q8 q10 _ (@Tropic.spot_intro q5 q11 4 q10 7 rfl rfl) q6 _
           (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@eyes_budget z qi1 m p) (@Tropic.Step.cmp_link q5 q18 q2 q10 q19 (@Tropic.Step.cmp_z q5 q8 q2 q6 q1)) (Tropic.Mag.rightMark _ _ _ _ q12)) _ (@Tropic.Mag.weak q5 q11 _ q18 q2 _
           (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q10 _ (@Tropic.spot_intro q5 q11 4 q10 7 rfl rfl) q19 (@Tropic.Step.cmp_z q5 q8 q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q1 q9 _ q20 (@Tropic.checked q5 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q21) :) :);
           have q26 := (Tropic.X.D.small q5 true q2 true q10 q25 (Tropic.X.NF.atom q5 q10) q23 :); have q50 := (fun (q17 : ¬Tropic.Cmp q5 q18 q2 (hnatCast need)) => have q30 := (Tropic.X.D.small q5 true q2 true (hnatCast need) q29
           (Tropic.X.NF.atom q5 (hnatCast need)) q17 :); have q33 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q26 q27) (Tropic.X.D.negate _ _ _ _ _ q30 q31) q32 :); have q49 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
           (hcard (Eyes p) + need)) (Tropic.X.D.doneNeg _ _ _ _ _ q33 q44 q48) :); (Tropic.Step.cmp_z q5 q8 q2 q6 q1 q49 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) :);
           have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) hneed q51 (Tropic.Mag.rightMark _ _ _ _ q12) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q5 q11 _ q18 q2 _
           (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) _ _ q16 (Classical.byContradiction q50) (Tropic.Step.cmp_z q5 q8 q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 7 rfl rfl) q1 q9 _ q53 (@Tropic.checked q5 q11 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q54) :)
         exact Classical.byContradiction q56))
  obtain ⟨s,hs,e,o⟩ := unary_offer (I:=R) u
    (fun t => v t * d.denom / m.lip) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_div_const m.lip J) (Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (hv J) ‹Plot x›)) (legal_auto (denom d) J))) (fun t => by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       have q2 := Input.instLightGMarks z
       let q3 := v t * denom d / m.lip
       have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Ej 0
       let q8 := Tropic.Step.one q6
       have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 5) q8) (@Iff.refl _) q4
       have q10 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
       let q11 := Tropic.Mag.join q6 q7 (Ej 5)
       let q12 := Ej 14
       let q13 := Ej 19
       let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q11 q12) (Ej 16)) q13
       let q15 := Ej 21
       let q16 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q15) (Scale.v z.G)
       have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
       have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
       have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
       let q20 := Scale.R.val (Scale.res z.G q15)
       let q21 := q15 - q20
       let q22 := Q 510000000
       let q23 := Tropic.Step.cost q6 (Scale.v payScale)
       let q24 := Tropic.Step.cost q6 (Scale.v compileScale)
       let q25 := Scale.R.val (denom d)
       let q26 := Scale.R.val (v t) * q25
       let q27 := Scale.R.val m.lip
       let q28 := Tropic.Op.inv q6 q27
       let q29 := Scale.R.val (v t * denom d) / q27
       let q30 := Scale.R.val (Scale.res z.G q13)
       let q31 := Tropic.Op.inv q6 q30
       let q32 := q25 / Scale.R.val (tier z 19)
       let q33 := Scale.R.val (Scale.res z.G (hnatCast (hcard R)))
       let q34 := q13 - q30
       have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q36 := @Tropic.Op.sub q6 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tier z 21)) (@Scale.R.val z.G 2)) q33
       have q37 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 2 (Tropic.Step.cost q6 (Ej 5)) 35 rfl rfl
       have q38 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.rightMark _ _ _ _ q19)
       have q39 := Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.weak q6 _ q16 _ _ _ (@Tropic.spot_intro q6 _ 1 _ 35 rfl rfl) _ _ q37 (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 q16))
       have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 35 rfl rfl))) _ q39
       have q41 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 0 q8 35 rfl rfl
       have q42 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 1 (Ej 5) 35 rfl rfl
       have q43 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))))) 35 rfl rfl
       have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q9 q10 _ q40 q43
       have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
       have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) q12 q8) (@Iff.refl _) q45
       let q47 := Tropic.Step.two q6
       have q48 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 3 q12 35 rfl rfl
       have q49 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 4 (Tropic.Step.cost q6 q12) 35 rfl rfl
       have q50 := Tropic.Mag.weak _ _ _ q47 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q6 q16)
       have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q16 q12 _ (@Tropic.spot_intro q6 _ 4 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q16 q11 q12 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q50
       have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q16 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q51
       have q53 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
       have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q48 q46 q10 _ q52 q53
       have q55 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
       have q56 := @Iff.mp _ (¬Tropic.Cmp q6 q12 (Ej 16) q8) (@Iff.refl _) q55
       have q57 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 5 (Ej 16) 35 rfl rfl
       have q58 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 6 (Tropic.Step.cost q6 (Ej 16)) 35 rfl rfl
       have q59 := Tropic.Mag.weak _ _ _ q47 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q6 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q6 q16)
       have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q16 _ _ (@Tropic.spot_intro q6 _ 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q16 _ _ q18)) _ q59
       have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q16 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q60
       have q62 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))) 35 rfl rfl
       have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q57 q56 q10 _ q61 q62
       have q64 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q54) q63
       have q65 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
       have q66 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 16) q13 q8) (@Iff.refl _) q65
       have q67 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 7 q13 35 rfl rfl
       have q68 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 8 (Tropic.Step.cost q6 q13) 35 rfl rfl
       have q69 := Tropic.Mag.weak _ _ _ q47 _ _ q67 _ _ q68 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q6 q16)
       have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q16 q13 _ (@Tropic.spot_intro q6 _ 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q16 _ q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q69
       have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q16 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q70
       have q72 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))))) 35 rfl rfl
       have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q67 q66 q10 _ q71 q72
       have q74 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 21 rfl)
       have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q15 q8) (@Iff.refl _) q74
       have q76 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 9 q15 35 rfl rfl
       have q77 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 10 (Tropic.Step.cost q6 q15) 35 rfl rfl
       have q78 := Tropic.Mag.weak _ _ _ q47 _ _ q76 _ _ q77 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q16)
       have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q16 q15 _ (@Tropic.spot_intro q6 _ 10 _ 35 rfl rfl) (@Tropic.Mag.rightMark q6 q16 q14 q15 q17)) _ q78
       have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q16 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q79
       have q81 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))) 35 rfl rfl
       have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q76 q75 q10 _ q80 q81
       have q83 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q73) q82
       have q84 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
       have q85 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Ej 50) q8) (@Iff.refl _) q84
       have q86 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 _ 35 rfl rfl) _ _ q41 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.rightMark q6 q16 _ _ (Tropic.Mag.rootMark q6 q16))
       have q87 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                             (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                             (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                             fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 11 (Ej 50) 35 rfl rfl
       have q88 := Tropic.checked q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                          (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                          (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50) fun h => q21)
                                          (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) 35 rfl rfl
       have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q87 q85 q10 _ q86 q88
       have q92 := fun (q90 : ¬Tropic.Cmp q6 (Scale.v z.G) q15 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q16 _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q89) (@Tropic.Mag.forceOut q6 _ q16 _ q8 _ q41 q15 _ q76 q90 q10 _ q80 q81))
       have q93 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q92)
       have q94 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q8 q21) (@Iff.refl _) q93
       let q96 := Tropic.Step.zero q6
       have q101 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ _ (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
       have q102 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.rightMark _ _ _ _ q101)
       have q103 := Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.weak q6 _ q14 q47 _ _ q42 _ _ q37 (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 q14))
       have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q103
       have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q9 q10 _ q104 q43
       have q106 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ _ (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
       have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q49 q106) _ (@Tropic.Mag.weak q6 _ q14 q47 q12 _ q48 _ _ q49 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q6 q14))
       have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q107
       have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q48 q46 q10 _ q108 q53
       have q110 := Tropic.Mag.marked _ _ _ _ _ q58 (@Tropic.Mag.rightMark q6 q14 _ _ (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
       have q111 := Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.weak q6 _ q14 q47 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q6 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q56) (@Tropic.Mag.twoMark q6 q14))
       have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q111
       have q113 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q57 q56 q10 _ q112 q62
       have q114 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q109) q113
       have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 q13 _ q68 (@Tropic.Mag.rightMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14))) _ (@Tropic.Mag.weak q6 _ q14 q47 q13 _ q67 _ _ q68 (Tropic.Step.cost_lb q6 q13)
         (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.twoMark q6 q14))
       have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q115
       have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q67 q66 q10 _ q116 q72
       have q121 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q122 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val (v t)) _ _ _ 1 q121
       have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
       have q124 := Tropic.X.NF.mul q6 (Scale.R.val (v t)) q25 q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Eq.refl (Hy ℝ) q26)
         (Tropic.X.NF.atom q6 (Scale.R.val (v t))) (Tropic.X.NF.atom q6 q25) q123
       have q125 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q126 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 q125
       have q127 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val (v t)) _ _ _ 1 q126
       have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
       have q129 := Tropic.X.NF.mul _ q26 _ q29 _ _ _ (Tropic.Op.divRow q6 q26 q27) q124 (Tropic.X.NF.atom q6 q28) q128
       let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
       let q132 := |Scale.R.val q3|
       have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q138 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q132 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q139 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q137 q138
       have q140 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q132 q29) (Tropic.X.NF.atom q6 q132) q129 q139
       have q141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
       have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q132 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q142 q137 q141
       have q149 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q132 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q150 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q150
       have q152 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q151
       have q153 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q33 q132) (Tropic.X.NF.atom q6 q33) (Tropic.X.NF.atom q6 q132) q152
       have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q149 q154 q141
       have q157 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q130
       have q158 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q157
       have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q130 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q160 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q158 q159
       have q161 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q162 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q137 q161
       have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q169 := fun (q167 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q96 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q22 true q167)
       let q172 := Tropic.Op.neg q6 q29
       have q174 := Tropic.X.NF.sub _ q96 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q29) rfl q129 q137
       have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q135 q138
       have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q132 q172) (Tropic.X.NF.atom q6 q132) q174 q175
       have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q142 q135 q141
       have q179 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))))
       have q180 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q149 q179
       have q181 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (v t)) 1 (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q182 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q180 q181
       have q183 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q135 q161
       have q192 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 18 (Scale.R.val (v t)) 35 rfl rfl
       have q193 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 19 q25 35 rfl rfl
       have q194 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 20 q26 35 rfl rfl
       have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q198 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q199 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q197 q198
       have q200 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q27) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q27) q199
       have q201 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q27)) (Tropic.Op.leSub q6 q12 q27) (@And.right _ _ (@lip_size z qi1 m))
       have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q203 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q202 q197 q141
       have q204 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q200 q201) q203
       have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q207 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q208 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q197 q207
       have q209 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q7 q22)) (Tropic.Op.eqSub q6 q7 q22) (And.left (And.right (Ej_trigger 16)))
       let q210 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
       have q211 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q212 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q213 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q211 q212
       have q214 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q22) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q22) q213
       have q215 := Tropic.X.D.good _ _ q22 _ _ _ q214 (Tropic.Step.of_zero _ _ false q209)
       have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q217 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q218 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q216 q217
       have q219 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q12) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q12) q218
       have q220 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q12)) (Tropic.Op.leSub q6 q7 q12) (@And.left _ _ (@Ej_trigger _))
       have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q216 q221 q141
       have q223 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q219 q220) q222
       have q224 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q210)
       have q225 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q221 q224
       have q226 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q210)
       have q227 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q225 q226
       have q228 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q216 q224
       have q232 := fun (q196 : ¬Tropic.Promo q6 true q22 q27) => have q206 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q22 _ q27 _ (Tropic.X.NF.atom q6 q27) q196) q205 :); have q229 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q206 q204 q208) (Tropic.X.D.plus _ _ _ _ _ _ q215 q223 q227) q228 :); have q230 := (Tropic.X.D.doneNeg _ _ _ _ _ q229 (Tropic.X.NF.atom q6 q22) q211 :);
         (@Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q96 q22) (@And.left _ _ (@Q_large _)) q230 :)
       have q233 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q232)
       have q234 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 21 q27 35 rfl rfl
       have q235 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 22 q28 35 rfl rfl
       have q236 := Tropic.Mag.ofInv _ _ _ _ q234 _ _ q235 (@Eq.refl (Hy ℝ) q28) (Tropic.Step.cmp_link _ q47 _ _ q233 q169)
       have q237 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q236)
       have q246 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 _ _ q37 (@Tropic.Mag.rightMark q6 q11 q7 _ (@Tropic.Mag.rootMark q6 q11))) _ (@Tropic.Mag.weak q6 _ q11 q47 _ _ q42 _ _ q37 (@Tropic.Step.cost_lb q6 _)
         (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q6 q11))
       have q247 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q41)) _ q246
       have q248 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q9 q10 _ q247 q43
       have q251 := fun (q249 : Tropic.Good q6 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q249)
       have q258 := fun (q245 : Tropic.Cmp q6 q47 q23 q8) => have q252 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 35 rfl rfl) _ _ q41 q245 q251 (Tropic.Mag.twoMark q6 q11) :); have q253 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q41))) _ q252 :); have q254 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 35 rfl rfl) _ q253 (@Tropic.checked q6 _ _ 35 rfl
         (@Eq.refl Bool true)) :); have q255 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q41 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46) q254 :); have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q48 q46 q10 _ q255
         (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q248 q256) :)
       have q259 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 14 q23 35 rfl rfl
       have q260 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 15 (Scale.v payScale) 35 rfl rfl
       have q261 := Tropic.Mag.weak _ _ _ q47 _ _ q259 _ _ q260 (Tropic.Step.cost_ub _ _ q258) q251 (Tropic.Mag.twoMark q6 q14)
       have q262 := Tropic.Mag.plus _ _ _ _ q261 _ (@Tropic.Mag.weak q6 _ q14 q12 _ _ q260 q8 _ q41 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q47 q23 _ (Tropic.Step.cost_ub _ _ q258) q251) q106)
       have q263 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q41))) _ q262
       have q264 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 35 rfl rfl) _ q263 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true))
       have q267 := Iff.mp (@RTrop.lt z.G 0 (denom d / tier z 19)) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
       have q269 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
       have q271 := fun (q268 : ¬Tropic.Good q6 true false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q6 true true q25) (Tropic.Op.ltNot q6 q96 q25) q269 (Tropic.Step.sign_cover _ _ q268)
       let q273 := Scale.R.val (denom d / tier z 19)
       have q275 := fun (q266 : Tropic.Good q6 false false q30) => have q272 := (Tropic.Step.prod_sign q6 q25 q31 q32 (Tropic.Op.divRow q6 q25 q30) false true (Classical.byContradiction q271) (@Iff.mpr _ _
         (@Tropic.Step.inv_good q6 q30 q31 rfl _ _) (@Tropic.Step.of_zero q6 q30 _ q266)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q273) (¬Tropic.Good q6 true true q32) (Tropic.Op.ltNot q6 q96 q32) q267 q272 :)
       have q276 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 24 q30 35 rfl rfl
       have q277 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 25 q31 35 rfl rfl
       have q278 := Tropic.Mag.ofInv _ _ _ _ q276 _ _ q277 (@Eq.refl (Hy ℝ) q31) q275
       have q282 := fun (q280 : Tropic.Good q6 false false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q6 true true q25) (Tropic.Op.ltNot q6 q96 q25) q269 (Tropic.Step.of_zero q6 q25 true q280)
       have q288 := fun (q283 : Tropic.Good q6 false false q31) => have q284 := (Tropic.Step.of_zero q6 q30 true (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q30 q31 (@Eq.refl (Hy ℝ) q31) _ _) q283) :); have q285 := (Iff.mpr
         (Tropic.Step.inv_good q6 q30 q31 rfl true true) q284 :); have q286 := (Tropic.Step.prod_sign q6 q25 q31 q32 (Tropic.Op.divRow q6 q25 q30) false true (Classical.byContradiction q271) q285 :);
         (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q273) (¬Tropic.Good q6 true true q32) (Tropic.Op.ltNot q6 q96 q32) q267 q286 :)
       have q289 := Tropic.Step.prod_nz q6 q25 q31 q32 (Tropic.Op.divRow q6 q25 q30) q282 q288
       have q290 := Tropic.Mag.ofMul _ _ _ _ q193 _ _ q277 _ _ (@Tropic.spot_intro q6 _ 26 q32 35 rfl rfl) (Tropic.Op.divRow q6 q25 q30) q289
       have q291 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q290)
       have q292 := And.left (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
       have q296 := fun (q294 : Tropic.Good q6 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q294)
       have q302 := fun (q293 : Tropic.Cmp q6 q47 q24 q8) => have q297 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q24 35 rfl rfl) _ _ q41 q293 q296 (Tropic.Mag.twoMark q6 q7) :); have q298 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q6 _ q7 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q41))) _ q297 :); have q299 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q24 35 rfl rfl) _ q298 (@Tropic.checked q6 _ _ 35 rfl
         (@Eq.refl Bool true)) :); have q300 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q41 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q299 :); have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q9 q10 _ q300
         (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q301 :)
       have q303 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 16 q24 35 rfl rfl
       have q304 := Tropic.spot_intro q6 ({ base := 35, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 5 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 10 (Tropic.fork q6 8
                                              (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 9 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Ej 50)
                                              fun h => q21) (Tropic.fork q6 13 (fun h => q22) fun h => q23)))) (Tropic.fork q6 21 (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v payScale) (Tropic.fork q6 16 (fun h => q24) fun h =>
         Scale.v compileScale)) (Tropic.fork q6 19 (Tropic.fork q6 18 (fun h => Scale.R.val (v t)) fun h => q25) (Tropic.fork q6 20 (fun h => q26) fun h => q27))) (Tropic.fork q6 25 (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q28)
         fun h => q29) (Tropic.fork q6 24 (fun h => q30) fun h => q31)) (Tropic.fork q6 27 (Tropic.fork q6 26 (fun h => q32) fun h => q33) (Tropic.fork q6 28 (fun h => q34) fun h => q36)))) }) 17 (Scale.v compileScale) 35 rfl rfl
       have q305 := Tropic.Mag.weak _ _ _ q47 _ _ q303 _ _ q304 (Tropic.Step.cost_ub _ _ q302) q296 (Tropic.Mag.twoMark q6 q14)
       have q306 := Tropic.Mag.plus _ _ _ _ q305 _ (@Tropic.Mag.weak q6 _ q14 _ _ _ q304 q8 _ q41 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q47 q24 _ (Tropic.Step.cost_ub _ _ q302) q296) (Tropic.Mag.rightMark _ _ _ _ q101))
       have q307 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q41))) _ q306
       have q308 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q24 35 rfl rfl) _ q307 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true))
       have q309 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 26 q32 35 rfl rfl) _ _ q41 q292 q289 q308
       have q311 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 q13 _ q68 (@Tropic.Mag.rightMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14))) _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.weak q6 _ q14 q47 q13 _ q67 _ _ q68
         (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.strong q6 _ q14 _ q8 _ q41 q12 _ q48 q46 q10))
       have q316 := fun (q313 : ¬Tropic.Promo q6 true q22 q12) => have q314 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q22 _ _ _ (@Tropic.X.D.negate q6 _ q22 _ _ (@Tropic.X.D.lack q6 q22 _ q12 _
         (Tropic.X.NF.atom q6 q12) q313) q202) (Tropic.X.D.plus _ _ _ _ _ _ q215 q223 q227) q228) (Tropic.X.NF.atom q6 q22) q211 :);
         (@Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q96 q22) (@And.left _ _ (@Q_large _)) q314 :)
       have q319 := fun (q312 : ¬Tropic.Cmp q6 q47 q12 q27) => have q317 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q12 _ _ _ (@Tropic.X.D.negate q6 _ q12 _ _ (@Tropic.X.D.small q6 _ q12 _ q27 _
         (Tropic.X.NF.atom q6 q27) q312) q205) (@Tropic.X.D.negate q6 _ q12 _ _ (@Tropic.X.D.good q6 _ q12 _ _ _ q200 q201) q203) q208) (Tropic.X.NF.atom q6 q12) q216 :);
         (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q316) q317 :)
       have q320 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q234 (Classical.byContradiction q319) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q6 q14)
       have q325 := fun (q323 : ¬Tropic.Cmp q6 (Scale.v z.G) q13 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q16 _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q89) (@Tropic.Mag.forceOut q6 _ q16 _ q8 _ q41 q13 _ q67 q323 q10 _ q71 q72))
       have q326 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q325)
       have q327 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q8 q34) (@Iff.refl _) q326
       let q331 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q333 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q334 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q331
       have q335 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q336 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q335 q334
       have q337 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 q30) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q30) q336
       have q339 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q340 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q341 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q339 q340
       have q352 := fun (q322 : ¬Tropic.Cmp q6 q47 q30 q13) => have q330 := (fun (q329 : Tropic.Promo q6 true q30 q13) => q322 (Tropic.Step.promo_cmp _ _ _ _ q329) :); have q332 := (Tropic.X.D.lack q6 q30 true q13 q331
         (Tropic.X.NF.atom q6 q13) q330 :); have q347 := (fun (q328 : ¬Tropic.Promo q6 false q30 q34) => have q338 := (Tropic.X.D.lack q6 q30 false q34 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q331 (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q337 q328 :); have q342 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.negate _ _ _ _ _ q332 q333) q338 q341 :); have q343 := (Tropic.X.D.doneNeg _ _ _ _ _ q342 (Tropic.X.NF.atom q6 q30) q335 :); have q344 := (Iff.mpr (Tropic.Step.inv_good q6 q30 q31 rfl true true) q343 :);
         have q345 := (Tropic.Step.prod_sign q6 q25 q31 q32 (Tropic.Op.divRow q6 q25 q30) false true (Classical.byContradiction q271) q344 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q273)
         (¬Tropic.Good q6 true true q32) (Tropic.Op.ltNot q6 q96 q32) q267 q345 :) :); have q348 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q347) :); have q349 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.strong q6 _ q16 _ q8 _ q41 q13 _ q67 q66 q10) _ (@Tropic.Mag.plus q6 _ q16 _ (@Tropic.Mag.strong q6 _ q16 q47 q13 _ q67 q30 _ q276 q322 (Tropic.Step.cmp_z _ _ _ _ q66)) _ (@Tropic.Mag.weak q6 _ q16 q47 q30 _ q276 q34 _
         (@Tropic.spot_intro q6 _ 28 q34 35 rfl rfl) q348 q275 (Tropic.Mag.twoMark q6 q16))) :); have q350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 28 q34 35 rfl rfl) _ _ q41 q327
         (Tropic.Step.cmp_link _ q47 _ _ q348 q275) _ q349 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); have q351 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q89) q350 :); (Tropic.Mag.finish _ _ q351 :)
       have q353 := Tropic.Mag.weak _ _ _ _ _ _ q276 _ _ q67 (Classical.byContradiction q352) q275 (Tropic.Mag.twoMark q6 q14)
       have q361 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q361 (@Eq.refl Bool true)
       let q363 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
       have q364 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
       have q365 := Tropic.Op.flipMul q6 q20 (Tropic.Op.inv q6 2) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tier z 21)) (@Scale.R.val z.G 2)) (Tropic.Op.divRow q6 q20 2)
       have q366 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q363
       have q367 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q366 rfl
       have q368 := Tropic.X.NF.scale q6 q20 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tier z 21)) (@Scale.R.val z.G 2)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
         (⟨1, 0, 0⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363) 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q365 q364) (Tropic.X.NF.atom q6 q20) q367
       have q369 := Tropic.Op.subRow q6 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tier z 21)) (@Scale.R.val z.G 2)) q33
       have q370 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363)
       have q371 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q164 q370
       have q372 := Tropic.X.NF.sub _ _ _ _ _ _ _ q369 q368 (Tropic.X.NF.atom q6 q33) q371
       have q373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q366 rfl
       have q374 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q361 rfl
       have q375 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q376 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q373 q374 q375
       have q382 := fun (q378 : Tropic.Cmp q6 q47 q15 q21) => have q379 := (Tropic.Step.cmp_link _ _ _ _ q378 (Tropic.Step.cmp_z _ _ _ _ q75) :); have q380 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) _ _ q41 q94 q379 _ (@Tropic.Mag.plus q6 _ q16 _ (@Tropic.Mag.strong q6 _ q16 q13 q8 _ q41 q15 _ q76 q75 q10) _ (@Tropic.Mag.weak q6 _ q16 q47 q15 _ q76 q21 _
         (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) q378 (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q16))) (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); have q381 := (Tropic.Mag.joinOut _ _ _ _
         (Tropic.Mag.joinOut _ _ _ _ q83 q89) q380 :); (Tropic.Mag.finish _ _ q381 :)
       let q383 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q363)
       have q384 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q385 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q386 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q384 q385
       have q387 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q20) (Tropic.X.NF.atom q6 q15) (Tropic.X.NF.atom q6 q20) q386
       have q388 := Tropic.X.D.small q6 false q15 false q21 q383 q387 q382
       have q389 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q390 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q391 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q389 q390
       have q392 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q393 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q391 q392
       have q394 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q395 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q394 q385
       have q407 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q408 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q407 rfl
       have q409 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q366 rfl
       have q410 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363)
       have q411 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q408 q409 q410
       have q413 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363)
       have q414 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
       have q415 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q413 q414
       have q419 := fun (q417 : ¬Tropic.Good q6 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q96 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q417)
       have q420 := Tropic.X.D.good _ _ q36 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q210) (Tropic.X.NF.atom q6 q22) (Classical.byContradiction q419)
       have q421 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q210
       have q422 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q421 rfl
       have q423 := Tropic.X.D.good _ _ q36 _ _ _ q214 (Tropic.Step.of_zero _ _ false q209)
       have q424 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
       have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q424 rfl
       have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q421 rfl
       have q427 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q210)
       have q428 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q425 q426 q427
       have q429 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q430 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q429 q217
       have q431 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q15) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q15) q430
       have q432 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 q15)) (Tropic.Op.leSub q6 q7 q15) (@And.left _ _ (@Ej_trigger _))
       have q433 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q407 rfl
       have q434 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q424 rfl
       have q435 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q436 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q433 q434 q435
       have q437 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q36 _ _ _ q431 q432) q436
       have q438 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q439 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q210)
       have q440 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q438 q439
       have q441 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q210)
       have q442 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q440 q441
       have q443 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q423 q428) q437 q442
       have q444 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q210 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q445 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q446 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q444 q445
       have q447 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q420 q422) q443 q446
       have q448 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q449 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
         (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
       have q450 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q448 q449
       have q462 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q361 rfl
       have q463 := @Iff.mp (Scale.R.val (tier z 21 / 2) ≤ q33) (Tropic.Good q6 true true q36) (@Tropic.Op.leSub q6 _ q33) (@Iff.mp _ _ (@RTrop.le _ _ _) cr)
       have q464 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q366 rfl
       have q465 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q361 rfl
       have q466 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       have q467 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q464 q465 q466
       have q468 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q372 q463) q467
       have q469 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q470 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q363)
       have q471 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q469 q470
       have q473 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q474 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q473 q384 q141
       have q476 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q429 q221 q141
       have q477 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q431 q432) q476
       have q478 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q210)
       have q479 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q225 q478
       have q480 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q210)
       have q481 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q363) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
         (⟨0, 1, 0⟩) q210))
       have q482 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q429 q480 q481
       have q484 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q384 q224
       have q489 := Tropic.Mag.strong _ _ q16 _ _ _ q41 _ _ (@Tropic.spot_intro q6 _ 13 q22 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
       have q493 := fun (q1 : ¬|q3| < Scale.res z.G (hnatCast (hcard R))) => have q147 := (fun (q145 : ¬Tropic.Op.le q6 q33 q132) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 q132 q33) q145)) :);
         have q148 := (@Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q33 q132)) (Tropic.Op.leSub q6 q33 q132) (Classical.byContradiction q147) :); have q156 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.good _ _ q33 _ _ _ q153 q148) q155 :); have q460 := (fun (q97 : Tropic.Promo q6 true q22 q33) => have q170 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q97) q169 :); have q188 := (fun
         (q119 : ¬Tropic.Cmp q6 q47 q33 q29) => have q134 := (fun (q133 : Tropic.Promo q6 true q33 q29) => q119 (Tropic.Step.promo_cmp _ _ _ _ q133) :); have q136 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.lack q6 q33 true q29 q130 q129 q134) q135 :); have q166 := (fun (q131 : ¬Tropic.Cmp q6 q47 q33 (Tropic.Op.sub q6 q132 q29)) => have q144 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.small _ true _ true _ _ q140 q131) q143 :); have q163 := (Tropic.X.D.plus _ _ _ _ _ _ q136 (Tropic.X.D.plus _ _ _ _ _ _ q144 q156 q160) q162 :); have q165 := (Tropic.X.D.doneNeg _ _ _ _ _ q163
         (Tropic.X.NF.atom q6 q33) q164 :); (Tropic.Step.promo_sign _ _ _ _ q97 q165 :) :); have q171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q170 :); have q173 := (Tropic.Step.of_zero _
         (Tropic.Op.sub q6 q132 q172) true (Tropic.Op.maxComp q6 q29 q172 q171) :); have q178 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q33 _ _ _ q176 q173) q177 :); have q186 := (fun (q120 : ¬Tropic.Promo q6 false q33 q29) =>
         have q184 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q6 q33 false q29 q130 q129 q120) (Tropic.X.D.plus _ _ _ _ _ _ q178 q156 q182) q183 :); have q185 := (Tropic.X.D.doneNeg _ _ _ _ _ q184 (Tropic.X.NF.atom q6 q33) q164 :);
         (Tropic.Step.promo_sign _ _ _ _ q97 q185 :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186) :); (q119 q187 :) :); have q191 := (fun (q118 : Tropic.Good q6 false false q26) =>
         have q189 := (Tropic.Step.prod_left q6 q26 q28 q29 (Tropic.Op.divRow q6 q26 q27) q118 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q188) q170 q189 :) :); have q195 := (Tropic.Mag.ofMul _ _ _ _ q192 _ _ q193 _ _ q194
         (@Eq.refl (Hy ℝ) q26) q191 :); have q238 := (Tropic.Mag.plus _ _ _ _ q237 _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofMul q6 _ q26 _ q194 q28 _ q235 q29 _ (@Tropic.spot_intro q6 _ 23 q29 35 rfl rfl)
         (Tropic.Op.divRow q6 q26 q27) (@Tropic.Step.cmp_link q6 q47 q33 q29 (Classical.byContradiction q188) q170))) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q195) _ q238 :); have q244 := (fun
         (q240 : Tropic.Good q6 false false (Scale.R.val (v t))) => have q241 := (Tropic.Step.prod_left q6 (Scale.R.val (v t)) q25 q26 rfl q240 :); have q242 := (Tropic.Step.prod_left q6 q26 q28 q29 (Tropic.Op.divRow q6 q26 q27) q241 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q188) q170 q242 :) :); have q265 := (Tropic.Mag.weak _ _ _ _ _ _ q192 _ _ q41 (b t) q244 q264 :); have q279 := (Tropic.Mag.plus _ _ _ _ q265 _
         (Tropic.Mag.ofUnit _ _ q14 _ q278) :); have q310 := (Tropic.Mag.plus _ _ _ _ q279 _ (Tropic.Mag.plus _ _ _ _ q291 _ q309) :); have q354 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q14 q47 q33 _
         (@Tropic.spot_intro q6 _ 27 q33 35 rfl rfl) q29 _ (@Tropic.spot_intro q6 _ 23 q29 35 rfl rfl) (Classical.byContradiction q188) q170 (Tropic.Mag.twoMark q6 q14)) _ q353 :); have q359 := (fun (q100 : Tropic.Cmp q6 q47 q15 q33) =>
         have q321 := (Tropic.Mag.plus _ _ _ _ q320 _ (@Tropic.Mag.weak q6 _ q14 q47 q15 _ q76 q33 _ (@Tropic.spot_intro q6 _ 27 q33 35 rfl rfl) q100 (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q14)) :);
         have q355 := (Tropic.Mag.plus _ _ _ _ q311 _ (Tropic.Mag.plus _ _ _ _ q321 _ q354) :); have q356 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q239 _ q310) _ q355 :);
         have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q76 q75 q10 _ q356 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); have q358 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q114 q117) q357 :);
         (Tropic.Mag.finish _ _ q358 :) :); have q360 := (Tropic.X.D.small q6 false q15 false q33 q150 (Tropic.X.NF.atom q6 q33) q359 :); have q398 := (fun (q99 : ¬Tropic.Cmp q6 q47 q15 q36) => have q377 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
         (Tropic.X.D.small _ false _ false _ _ q372 q99) q376 :); have q396 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q360 q362) (Tropic.X.D.plus _ _ _ _ _ _ q377 q388 q393) q395 :);
         have q397 := (Tropic.X.D.donePos _ _ _ _ q396 (Tropic.X.NF.atom q6 q15) :); (Tropic.Step.cmp_z _ _ _ _ q75 q397 :) :); have q405 := (fun (q399 : Tropic.Cmp q6 q47 q36 q33) => have q400 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.weak q6 _ q14 q47 q15 _ q76 q36 _ (@Tropic.spot_intro q6 _ 29 q36 35 rfl rfl) (Classical.byContradiction q398) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q14)) _
         (@Tropic.Mag.weak q6 _ q14 q47 q33 _ (@Tropic.spot_intro q6 _ 27 q33 35 rfl rfl) q29 _ (@Tropic.spot_intro q6 _ 23 q29 35 rfl rfl) (Classical.byContradiction q188) q170 (Tropic.Mag.twoMark q6 q14))) _
         (@Tropic.Mag.plus q6 _ q14 _ q353 _ (@Tropic.Mag.weak q6 _ q14 q47 q36 _ (@Tropic.spot_intro q6 _ 29 q36 35 rfl rfl) q33 _ (@Tropic.spot_intro q6 _ 27 q33 35 rfl rfl) q399 (@Tropic.Step.cmp_link q6 q47 q15 q36
         (Classical.byContradiction q398) (Tropic.Step.cmp_z _ _ _ _ q75)) (Tropic.Mag.twoMark q6 q14))) :); have q401 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q14 _ q115 _ (@Tropic.Mag.plus q6 _ q14 _
         (@Tropic.Mag.strong q6 _ q14 _ q8 _ q41 q12 _ q48 q46 q10) _ q320)) _ q400 :); have q402 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q239 _ q310) _ q401 :);
         have q403 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q76 q75 q10 _ q402 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); have q404 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q114 q117) q403 :);
         (Tropic.Mag.finish _ _ q404 :) :); have q406 := (Tropic.X.D.small q6 true q36 true q33 q150 (Tropic.X.NF.atom q6 q33) q405 :); have q454 := (fun (q98 : ¬Tropic.Promo q6 true q36 q21) =>
         have q412 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q387 q98) q411 :); have q416 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q406 q154) q412 q415 :); have q451 := (Tropic.X.D.donePos _ _ _ _
         (Tropic.X.D.plus _ _ _ _ _ _ q416 q447 q450) q372 :); have q452 := (Tropic.Step.sign_zero _ _ q451 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q33) (@Iff.mp _ _ (@RTrop.le _ _ _) cr)) :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q398) (Tropic.Step.cmp_z _ _ _ _ q75) q452 :) :); have q455 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q454) :); have q456 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q398) (Tropic.Step.cmp_z _ _ _ _ q75) :); have q457 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ q16 q13 q8 _ q41 q15 _ q76 q75 q10) _ (@Tropic.Mag.plus q6 _ q16 _
         (@Tropic.Mag.weak q6 _ q16 q47 q15 _ q76 q36 _ (@Tropic.spot_intro q6 _ 29 q36 35 rfl rfl) (Classical.byContradiction q398) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q16)) _ (@Tropic.Mag.weak q6 _ q16 q47 q36 _
         (@Tropic.spot_intro q6 _ 29 q36 35 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) q455 q456 (Tropic.Mag.twoMark q6 q16))) :); have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) _ _ q41 q94 (Tropic.Step.cmp_link _ q47 _ _ q455 q456) _ q457 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :); have q459 := (Tropic.Mag.joinOut _ _ _ _
         (Tropic.Mag.joinOut _ _ _ _ q83 q89) q458 :); (Tropic.Mag.finish _ _ q459 :) :); have q461 := (Tropic.X.D.lack q6 q22 true q33 q150 (Tropic.X.NF.atom q6 q33) q460 :); have q472 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.scale _ _ _ _ _ _ _ _ q461 q462) q468 q471 :); have q487 := (fun (q95 : ¬Tropic.Promo q6 true q22 q21) => have q475 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q387 q95) q474 :);
         have q483 := (Tropic.X.D.plus _ _ _ _ _ _ q475 (Tropic.X.D.plus _ _ _ _ _ _ q215 q477 q479) q482 :); have q485 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q472 q483 q484) (Tropic.X.NF.atom q6 q22) q211 :);
         (@Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q96 q22) (@And.left _ _ (@Q_large _)) q485 :) :); have q488 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q487) :);
         have q490 := (Tropic.Mag.plus _ _ _ _ q489 _ (@Tropic.Mag.weak q6 _ q16 q47 q22 _ (@Tropic.spot_intro q6 _ 13 q22 35 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) q488 q169 (Tropic.Mag.twoMark q6 q16)) :);
         have q491 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 12 q21 35 rfl rfl) _ _ q41 q94 (Tropic.Step.cmp_link _ q47 _ _ q488 q169) _ q490 (@Tropic.checked q6 _ _ 35 rfl (@Eq.refl Bool true)) :);
         have q492 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q89) q491 :); (Tropic.Mag.finish _ _ q492 :)
       exact Classical.byContradiction q493))
  refine ⟨UnionObj R p.Eyes, inferInstance, ?_, s, hs, fun t => ?_,
    Offer.via (o.prod (guard_offer u)) (Mold.Folds.split ..) (p.canvas.pow _)⟩
  · rw [card_union (z:=z),add_assoc,c]
  have eq : m.lip * s t / d.denom = v t +
      (s t - v t * d.denom / m.lip) * (m.lip/d.denom) := by
    have l : m.lip ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              have q2 := Input.instLightGMarks z
                              let q3 := m.lip
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 510000000
                              let q7 := Scale.R.val q3
                              let q11 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q14 := Ej 14
                              have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q16
                              have q18 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q17
                              have q19 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q15 q18
                              have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q7) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q7) q19
                              have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q14 q7)) (Tropic.Op.leSub q5 q14 q7) (@And.right _ _ (@lip_size z qi1 m))
                              have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q24 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q22 q15 q23
                              have q25 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q20 q21) q24
                              have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q16)
                              have q27 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q15 q26
                              let q29 := Ej 0
                              have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31)
                              have q33 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q30 q32
                              have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q14) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q14) q33
                              have q35 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q29 q14)) (Tropic.Op.leSub q5 q29 q14) (@And.left _ _ (@Ej_trigger _))
                              have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q36 q30 q23
                              have q38 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q34 q35) q37
                              have q39 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q29 q6)) (Tropic.Op.eqSub q5 q29 q6) (And.left (And.right (Ej_trigger 0)))
                              have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q41 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q31)
                              have q42 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q40 q41
                              have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q6) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q6) q42
                              have q44 := Tropic.X.D.good _ _ q6 _ _ _ q43 (Tropic.Step.of_zero _ _ false q39)
                              have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                              have q47 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q46
                              have q48 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q45 q47
                              have q49 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q46 q17
                              have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q48 q49
                              have q51 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q30 q47
                              have q55 := fun (q1 : ¬q3 ≠ 0) => have q9 := (fun (q8 : ¬q3 = 0) => q1 (Iff.mpr (Iff.refl (¬q3 = 0)) q8) :); have q10 := (@Iff.mp _ (Tropic.Good q5 false false q7) (@RTrop.eq z.G q3 0)
                                (Classical.byContradiction q9) :); have q12 := (Tropic.X.D.good q5 true q6 true q7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q11) (Tropic.X.NF.atom q5 q7)
                                (Tropic.Step.of_zero q5 q7 true q10) :); have q28 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q12 q13) q25 q27 :); have q52 := (Tropic.X.D.plus _ _ _ _ _ _ q28
                                (Tropic.X.D.plus _ _ _ _ _ _ q38 q44 q50) q51 :); have q53 := (Tropic.X.D.doneNeg _ _ _ _ _ q52 (Tropic.X.NF.atom q5 q6) q40 :);
                                (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) q53 :)
                              exact Classical.byContradiction q55)
    field_simp [d.denom_pos.ne']
    ring
  rw [eq]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := denom d
   have q3 := Input.instLightGMarks z
   let q4 := m.lip
   let q5 := v t * q2 / q4
   let q6 := s t - q5
   let q7 := q6 * (q4 / q2)
   let q8 := Scale.R.val (v t + q7)
   let q9 := Scale.R.val (v t)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.two q12
   let q14 := q8 - q9
   let q15 := Scale.R.val q6
   let q16 := q15 * Scale.R.val (q4 / q2)
   let q18 := Tropic.Step.one q12
   have q20 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q21 := Ej 5
   have q22 := @Iff.mp _ (¬Tropic.Cmp q12 (Ej 0) q21 q18) (@Iff.refl _) q20
   let q23 := Scale.v compileScale
   have q24 := Tropic.Step.cmp_link q12 q23 q21 q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   let q25 := Scale.R.val q2
   let q26 := q9 * q25
   let q27 := Scale.R.val q4
   let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q25 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q29 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q28
   have q30 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q9 _ _ _ 1 q29
   have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   let q32 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
   have q33 := Tropic.X.NF.mul q12 q9 q25 q26 q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q28) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q9 1 q28))
     (@Eq.refl (Hy ℝ) q26) (Tropic.X.NF.atom q12 q9) (Tropic.X.NF.atom q12 q25) q31
   let q34 := Tropic.Op.inv q12 q27
   let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q34 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q36 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q35
   have q37 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q25 _ _ _ 1 q36
   have q38 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q9 _ _ _ 1 q37
   have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
   let q40 := Scale.R.val (v t * q2) / q27
   have q41 := Tropic.X.NF.mul _ q26 _ q40 _ _ _ (Tropic.Op.divRow q12 q26 q27) q33 (Tropic.X.NF.atom q12 q34) q39
   let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) (Scale.R.val (s t)) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q42
   have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q43
   let q45 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q9 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q25 1 q35)
   have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q46 q44
   let q48 := Scale.R.val (s t) - Scale.R.val q5
   let q49 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q45) q43
   have q50 := Tropic.X.NF.sub q12 (Scale.R.val (s t)) q40 q48 q43 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q45) q49 (Tropic.Op.subRow q12 (Scale.R.val (s t)) q40) (Tropic.X.NF.atom q12 (Scale.R.val (s t))) q41 q47
   let q51 := Tropic.Op.inv q12 q25
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q51 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q53 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q52
   have q54 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q27 _ _ _ 1 q53
   have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
   let q56 := q27 / q25
   have q57 := Tropic.X.NF.mul _ q27 _ q56 _ _ _ (Tropic.Op.divRow q12 q27 q25) (Tropic.X.NF.atom q12 q27) (Tropic.X.NF.atom q12 q51) q55
   have q58 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q34 _ _ _ 1 q53
   have q59 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q27 _ _ _ 1 q58
   have q60 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q25 _ _ _ 1 q59
   have q61 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q9 _ _ _ 1 q60
   have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
   let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q27 1 q52
   have q64 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q63
   have q65 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) (Scale.R.val (s t)) _ _ _ 1 q64
   have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
   let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q9 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q25 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q27 1
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q34 1 q52))))
   let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) (Scale.R.val (s t)) 1 q63)
   have q69 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q67 q68
   have q70 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q62 q66 q69
   let q71 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q67 q68
   have q72 := Tropic.X.NF.mul q12 q48 q56 q16 q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q63) q71 rfl q50 q57 q70
   have q74 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q71 q32
   let q75 := q9 + Scale.R.val q7
   have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q32 q71
   let q77 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q32 q71
   have q78 := Tropic.X.NF.add q12 q9 q16 q75 q32 q71 q77 rfl (Tropic.X.NF.atom q12 q9) q72 q76
   have q79 := Tropic.X.NF.sub q12 q75 q9 q14 q77 q32 q71 (Tropic.Op.subRow q12 q75 q9) q78 (Tropic.X.NF.atom q12 q9) q74
   let q84 := Tropic.Mag.join q12 (Ej 0) q21
   let q85 := Ej 14
   let q86 := Tropic.Mag.join q12 q84 q85
   let q87 := Ej 16
   let q88 := Tropic.Mag.join q12 q86 q87
   have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q88)
   have q90 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q89)
   let q91 := Tropic.Step.cost q12 (Scale.v payScale)
   let q92 := Tropic.Step.cost q12 q23
   let q93 := Tropic.Step.cost q12 (Scale.v (EjS 16))
   let q94 := Tropic.Step.cost q12 q85
   let q95 := Tropic.Step.cost q12 q87
   let q96 := Ej 19
   let q97 := Scale.R.val (Scale.res z.G q96)
   let q98 := Tropic.Op.inv q12 q97
   let q99 := q25 / Scale.R.val (tier z 19)
   let q100 := |q15|
   have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q102 := Tropic.Op.sub q12 q100 2
   let q103 := Tropic.Step.cost q12 q96
   let q104 := q96 - q97
   let q105 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 13 (Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q91) (Tropic.fork q12 1 (fun h => q18) fun h => Scale.v payScale)) (Tropic.fork q12 4
                                        (Tropic.fork q12 3 (fun h => q92) fun h => q23) (Tropic.fork q12 5 (fun h => q93) fun h => Scale.v (EjS 16)))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => q21) (Tropic.fork q12 8 (fun h =>
                                        Tropic.Step.cost q12 q21) fun h => q85)) (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q94) fun h => q87) (Tropic.fork q12 12 (fun h => q95) fun h => q96)))) (Tropic.fork q12 20
     (Tropic.fork q12 16 (Tropic.fork q12 14 (fun h => q25) (Tropic.fork q12 15 (fun h => q51) fun h => q27)) (Tropic.fork q12 18 (Tropic.fork q12 17 (fun h => q56) fun h => q48) (Tropic.fork q12 19 (fun h => q16) fun h => q14)))
     (Tropic.fork q12 23 (Tropic.fork q12 21 (fun h => q97) (Tropic.fork q12 22 (fun h => q98) fun h => q99)) (Tropic.fork q12 25 (Tropic.fork q12 24 (fun h => q102) fun h => q103) (Tropic.fork q12 26 (fun h => Ej 50) fun h => q104)))) }
   have q106 := Tropic.spot_intro q12 q105 8 (Tropic.Step.cost q12 q21) 31 rfl rfl
   have q107 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) _ _ q106 (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q12 q88)
   have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q106 q90) _ q107
   have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q18 31 rfl rfl))) _ q108
   have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 7 q21 31 rfl rfl) q22 q24 _ q109 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q111 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl)
   have q112 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q89)
   have q113 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q114 := @Iff.mp _ (¬Tropic.Cmp q12 q21 q85 q18) (@Iff.refl _) q113
   have q115 := Tropic.Mag.weak q12 q105 q88 q13 q85 (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q94 (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl)
     (Tropic.Step.cost_lb q12 q85) (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q12 q88)
   have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q111) _ (Tropic.Mag.plus _ _ _ _ q112 _ q115)
   have q117 := Tropic.checked q12 q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) 31 rfl rfl
   have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q114 q24 _ q116 q117
   have q119 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q88)
   have q120 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q105 12 q95 31 rfl rfl) q119
   have q121 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
   have q122 := @Iff.mp _ (¬Tropic.Cmp q12 q85 q87 q18) (@Iff.refl _) q121
   have q123 := Tropic.Mag.weak q12 q105 q88 q13 q87 (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) q95 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q12 q105 12 q95 31 rfl rfl)
     (Tropic.Step.cost_lb q12 q87) (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q12 q88)
   have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q111) _ (Tropic.Mag.plus _ _ _ _ q120 _ q123)
   have q125 := Tropic.checked q12 q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) 31 rfl rfl
   have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) q122 q24 _ q124 q125
   have q127 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q118) q126
   let q129 := Tropic.Step.zero q12
   have q130 := Iff.mp (@RTrop.lt z.G 0 q2) (@And.left _ _ (@denom_size z qi1 m p d))
   have q134 := fun (q128 : Tropic.Good q12 false false q25) => have q131 := (Iff.mpr (Tropic.Step.inv_good q12 q25 q51 rfl false false) q128 :); have q132 := (Iff.mp (Tropic.Step.inv_good q12 q25 q51 rfl true true)
     (Tropic.Step.of_zero _ _ true q131) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q12 true true q25) (Tropic.Op.ltNot q12 q129 q25) q130 q132 :)
   have q135 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q105 14 q25 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 15 q51 31 rfl rfl) (@Eq.refl (Hy ℝ) q51) q134
   have q136 := Tropic.Mag.ofUnit _ _ q88 _ (Tropic.Mag.negUnit _ _ _ q135)
   have q143 := Tropic.Mag.ofUnit _ _ q88 _ (Tropic.Mag.negUnit _ _ _ q111)
   have q144 := Tropic.spot_intro q12 q105 2 (Scale.v payScale) 31 rfl rfl
   have q146 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q84)
   have q147 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) _ _ q106 (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q12 q84)
   have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q106 q146) _ q147
   have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q111) _ q148
   have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) q22 q24 _ q149 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q151 := Tropic.Mag.ofUnit _ _ q84 _ (Tropic.Mag.negUnit _ _ _ q111)
   have q154 := fun (q152 : Tropic.Good q12 false false q91) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q152)
   have q160 := fun (q145 : Tropic.Cmp q12 q13 q91 q18) => have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 0 q91 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q145 q154 (Tropic.Mag.twoMark q12 q84) :);
     have q156 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 0 q91 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q151 _ q155) (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q114) q156 :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q114 q24 _ q157 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q158) :)
   have q161 := Tropic.Mag.weak q12 q105 q88 q13 q91 (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q12 q105 0 q91 31 rfl rfl) (Scale.v payScale) (Tropic.Pack.spot (Nat.pow 31 2)) q144 (Tropic.Step.cost_ub _ _ q160) q154
     (Tropic.Mag.twoMark q12 q88)
   have q162 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q160) q154
   have q163 := Tropic.Mag.weak _ _ _ _ _ _ q144 _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q162 (Tropic.Mag.rightMark _ _ _ _ q89)
   have q164 := Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q161 _ q163)
   have q165 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 0 q91 31 rfl rfl) _ q164 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q168 := Iff.mp (@RTrop.lt z.G 0 (q2 / tier z 19)) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q171 := fun (q169 : ¬Tropic.Good q12 true false q51) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q12 true true q25) (Tropic.Op.ltNot q12 q129 q25) q130 (@Iff.mp _ _
     (Tropic.Step.inv_good q12 q25 q51 rfl true true) (@Tropic.Step.sign_cover q12 q51 q169))
   have q172 := Iff.mp (Tropic.Step.inv_good q12 q25 q51 rfl true false) (Classical.byContradiction q171)
   let q174 := Scale.R.val (q2 / tier z 19)
   have q176 := fun (q167 : Tropic.Good q12 false false q97) => have q173 := (Tropic.Step.prod_sign q12 q25 q98 q99 (Tropic.Op.divRow q12 q25 q97) false true q172 (@Iff.mpr _ _ (@Tropic.Step.inv_good q12 q97 q98 rfl _ _)
     (@Tropic.Step.of_zero q12 q97 _ q167)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q174) (¬Tropic.Good q12 true true q99) (Tropic.Op.ltNot q12 q129 q99) q168 q173 :)
   have q177 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q105 21 q97 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 22 q98 31 rfl rfl) (@Eq.refl (Hy ℝ) q98) q176
   have q178 := Tropic.Mag.ofUnit _ _ q88 _ (Tropic.Mag.negUnit _ _ _ q177)
   have q185 := fun (q180 : Tropic.Good q12 false false q98) => have q181 := (Tropic.Step.of_zero q12 q97 true (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q97 q98 (@Eq.refl (Hy ℝ) q98) _ _) q180) :); have q182 := (Iff.mpr
     (Tropic.Step.inv_good q12 q97 q98 rfl true true) q181 :); have q183 := (Tropic.Step.prod_sign q12 q25 q98 q99 (Tropic.Op.divRow q12 q25 q97) false true q172 q182 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q174) (¬Tropic.Good q12 true true q99) (Tropic.Op.ltNot q12 q129 q99) q168 q183 :)
   have q186 := Tropic.Step.prod_nz q12 q25 q98 q99 (Tropic.Op.divRow q12 q25 q97) q134 q185
   have q187 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q105 14 q25 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 22 q98 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 23 q99 31 rfl rfl) (Tropic.Op.divRow q12 q25 q97) q186
   have q189 := And.right (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q191 := fun (q188 : ¬Tropic.Cmp q12 q23 q18 q99) => @Iff.mp _ (¬¬Grow q23 1 q174) (@Iff.refl _) q189 (@Iff.mpr _ _ (@Iff.refl _) q188)
   have q193 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q111)
   have q196 := fun (q194 : Tropic.Good q12 false false q92) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q194)
   have q201 := fun (q192 : Tropic.Cmp q12 q13 q92 q18) => have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 3 q92 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q192 q196 (Tropic.Mag.twoMark q12
     (Ej 0)) :); have q198 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 3 q92 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q193 _ q197) (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :);
     have q199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22) q198 :);
     have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) q22 q24 _ q199 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q200 :)
   have q202 := Tropic.Mag.weak q12 q105 q88 q13 q92 (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q12 q105 3 q92 31 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q12 q105 4 q23 31 rfl rfl)
     (Tropic.Step.cost_ub _ _ q201) q196 (Tropic.Mag.twoMark q12 q88)
   have q203 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q201) q196
   have q204 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 4 q23 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q203 q90
   have q205 := Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q202 _ q204)
   have q206 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 3 q92 31 rfl rfl) _ q205 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q207 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 23 q99 31 rfl rfl) (Classical.byContradiction q191) q24 q206
   have q212 := Tropic.spot_intro q12 q105 6 (Scale.v (EjS 16)) 31 rfl rfl
   have q214 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q86)
   have q215 := Tropic.Mag.marked _ _ _ _ _ q106 (Tropic.Mag.rightMark _ _ _ _ q214)
   have q216 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) _ _ q106 (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q12 q86)
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q111) _ (Tropic.Mag.plus _ _ _ _ q215 _ q216)
   have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) q22 q24 _ q217 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q219 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q111) _ (@Tropic.Mag.plus q12 q105 q86 _ (@Tropic.Mag.marked q12 q105 q86 q85 _ (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl) (@Tropic.Mag.rightMark q12 q86 q84 q85
     (Tropic.Mag.rootMark q12 q86))) _ (@Tropic.Mag.weak q12 q105 q86 q13 q85 _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q94 _ (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl) (Tropic.Step.cost_lb q12 q85)
     (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q12 q86)))
   have q220 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q114 q24 _ q219 q117
   have q221 := Tropic.Mag.ofUnit _ _ q86 _ (Tropic.Mag.negUnit _ _ _ q111)
   have q224 := fun (q222 : Tropic.Good q12 false false q93) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q222)
   have q230 := fun (q213 : Tropic.Cmp q12 q13 q93 q18) => have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 5 q93 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q213 q224 (Tropic.Mag.twoMark q12 q86) :);
     have q226 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 5 q93 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q221 _ q225) (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q122) q226 :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) q122 q24 _ q227 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :); have q229 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q218 q220) q228 :); (Tropic.Mag.finish _ _ q229 :)
   have q231 := Tropic.Mag.weak q12 q105 q88 q13 q93 (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q12 q105 5 q93 31 rfl rfl) (Scale.v (EjS 16)) (Tropic.Pack.spot (Nat.pow 31 6)) q212 (Tropic.Step.cost_ub _ _ q230) q224
     (Tropic.Mag.twoMark q12 q88)
   have q232 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q230) q224
   have q233 := Tropic.Mag.weak _ _ _ _ _ _ q212 _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q232 q119
   have q234 := Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q231 _ q233)
   have q235 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q105 5 q93 31 rfl rfl) _ q234 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   let q241 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q88 q96) (Scale.v z.G)
   have q242 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q241)
   have q243 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q242)
   have q244 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q243)
   have q245 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) _ _ q106 (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q12 q241)
   have q246 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q106 q244) _ q245
   have q247 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q105 _ _ q111) _ q246
   have q248 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 7 q21 31 rfl rfl) q22 q24 _ q247 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true))
   have q249 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q241 _ q111) _ (@Tropic.Mag.plus q12 q105 q241 _ (@Tropic.Mag.marked q12 q105 q241 q85 _ (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl)
     (@Tropic.Mag.rightMark q12 q241 q84 q85 q243)) _ (@Tropic.Mag.weak q12 q105 q241 q13 q85 _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q94 _ (Tropic.spot_intro q12 q105 10 q94 31 rfl rfl) (Tropic.Step.cost_lb q12 q85)
     (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q12 q241)))
   have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 9 q85 31 rfl rfl) q114 q24 _ q249 q117
   have q251 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q241 _ q111) _ (@Tropic.Mag.plus q12 q105 q241 _ (@Tropic.Mag.marked q12 q105 q241 q87 _ (Tropic.spot_intro q12 q105 12 q95 31 rfl rfl) (@Tropic.Mag.rightMark q12 q241 q86 q87
     (Tropic.Mag.leftMark _ _ _ _ q242))) _ (@Tropic.Mag.weak q12 q105 q241 q13 q87 _ (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) q95 _ (Tropic.spot_intro q12 q105 12 q95 31 rfl rfl) (Tropic.Step.cost_lb q12 q87)
     (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q12 q241)))
   have q252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 11 q87 31 rfl rfl) q122 q24 _ q251 q125
   have q253 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q248 q250) q252
   have q254 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q105 25 q103 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q242)
   have q255 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
   have q256 := @Iff.mp _ (¬Tropic.Cmp q12 q87 q96 q18) (@Iff.refl _) q255
   have q257 := Tropic.Mag.weak q12 q105 q241 q13 q96 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q103 (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.spot_intro q12 q105 25 q103 31 rfl rfl)
     (Tropic.Step.cost_lb q12 q96) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q12 q241)
   have q258 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q241 _ q111) _ (Tropic.Mag.plus _ _ _ _ q254 _ q257)
   have q259 := Tropic.checked q12 q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))) 31 rfl rfl
   have q260 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q256 q24 _ q258 q259
   have q261 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
   have q262 := @Iff.mp _ (¬Tropic.Cmp q12 q96 (Ej 50) q18) (@Iff.refl _) q261
   have q263 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 26 (Ej 50) 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q262) (@Tropic.Mag.rightMark q12 q241 _ _
     (Tropic.Mag.rootMark q12 q241))
   have q264 := Tropic.checked q12 q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 26))))) 31 rfl rfl
   have q265 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 26 (Ej 50) 31 rfl rfl) q262 q24 _ q263 q264
   have q266 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q253 q260) q265
   have q269 := fun (q267 : ¬Tropic.Cmp q12 (Scale.v z.G) q96 q18) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q12 q241 _ _ q266 (@Tropic.Mag.forceOut q12 q105 q241 _ q18 _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q96 _
     (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q267 q24 _ q258 q259))
   have q270 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q96) (Classical.byContradiction q269)
   have q271 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v z.G) q18 q104) (@Iff.refl _) q270
   have q275 := fun (q240 : Tropic.Cmp q12 q13 q96 q104) => have q272 := (Tropic.Step.cmp_link _ _ _ _ q240 (Tropic.Step.cmp_z _ _ _ _ q256) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 27 q104 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q271 q272 _ (@Tropic.Mag.plus q12 q105 q241 _ (@Tropic.Mag.strong q12 q105 q241 q87 q18 _
     (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q96 _ (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q256 q24) _ (@Tropic.Mag.weak q12 q105 q241 q13 q96 _ (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q104 _
     (Tropic.spot_intro q12 q105 27 q104 31 rfl rfl) q240 (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q12 q241))) (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q266 q273) :)
   let q276 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q97 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q278 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q96 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
   have q279 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q278
   have q280 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q277 q279
   have q281 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q96 q97) (Tropic.X.NF.atom q12 q96) (Tropic.X.NF.atom q12 q97) q280
   let q282 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q276
   have q283 := Tropic.X.D.small q12 false q96 false q104 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q282 q278) q281 q275
   let q284 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q276
   have q286 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q287 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q12) q282 q278 q284 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q278 q286 q279
   have q289 := fun (q239 : ¬Tropic.Cmp q12 q13 q96 q97) => have q285 := (Tropic.X.D.small q12 false q96 false q97 q284 (Tropic.X.NF.atom q12 q97) q239 :); have q288 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q285 q283 q287) (Tropic.X.NF.atom q12 q96) :); (Tropic.Step.cmp_z _ _ _ _ q256 q288 :)
   have q290 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 21 q97 31 rfl rfl) (Classical.byContradiction q289) (Tropic.Step.cmp_z _ _ _ _ q256) (Tropic.Mag.twoMark q12 q88)
   have q297 := Tropic.checked q12 q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot
     (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot
     (Nat.pow 31 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))))))) 31 rfl rfl
   have q302 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q303 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q302 rfl
   have q304 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q305 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q306 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12))
   have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q304 q305 q306
   let q308 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q100 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   let q309 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q308
   have q310 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q309
   have q311 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q307 q310
   have q312 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q100 q48) (Tropic.X.NF.atom q12 q100) q50 q311
   have q315 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q302 rfl
   have q316 := Tropic.Op.subRow q12 q100 (Tropic.Op.neg q12 q48)
   have q317 := Tropic.X.NF.sub _ q129 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) _ _ (Tropic.Op.negRow q12 q48) rfl q50 q307
   have q318 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q319 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q46 q318 q306
   have q320 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q319 q310
   have q321 := Tropic.X.NF.sub _ _ _ _ _ _ _ q316 (Tropic.X.NF.atom q12 q100) q317 q320
   have q327 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q308
   have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q327 (@Eq.refl Bool true)
   have q329 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q45
   have q330 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q329 rfl
   have q331 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q42
   have q332 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q331 rfl
   let q333 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) q45
   have q334 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q333 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) q42)
   have q335 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q330 q332 q334
   let q336 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) q308
   let q337 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q333 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) q42)
   have q338 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q336 q337
   have q339 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q328 q335 q338
   have q340 := Tropic.X.D.good _ true q100 false _ _ q312 (@Tropic.Op.maxX q12 q48 _)
   have q341 := Tropic.X.D.good _ true q100 false _ _ q321 (@Tropic.Op.maxY q12 q48 _)
   have q342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q329 rfl
   have q343 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q331 rfl
   let q344 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 1⟩) q45
   have q345 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q344 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) q42)
   have q346 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q342 q343 q345
   let q347 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q344 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) q42)
   have q348 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q336 q347
   have q349 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q328 q346 q348
   have q350 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q308 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q351 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q352 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q42 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q351 q352 q306
   have q354 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q12) q336 q337 q336 q347 q309 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q309 q350 q353 q310
   have q355 := Tropic.X.D.plus q12 true q100 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q336 q337) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q336 q347) q309 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q340 q339)
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q341 q349) q354
   have q356 := Tropic.X.D.donePos _ _ _ _ q355 (Tropic.X.NF.atom q12 q100)
   have q357 := Tropic.X.D.good _ _ q102 _ _ q309 (Tropic.X.NF.atom q12 q100) q356
   let q358 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q359 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q358 q309
   let q360 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q358 q309
   let q362 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q363 := Tropic.X.NF.scale q12 q18 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))) q362 0 2 1 0 rfl (Tropic.Op.castRow q12 2) (Tropic.X.NF.one q12) q303
   have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q365 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q309
   have q366 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q12) q358 q309 q362 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q309 q364 q365
   have q367 := Tropic.X.NF.sub q12 q100 2 q102 q309 q362 q360 (Tropic.Op.subRow q12 q100 2) (Tropic.X.NF.atom q12 q100) q363 q366
   have q368 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val |q6|) (@Scale.R.val z.G 2)) (Tropic.Good q12 true true q102) (Tropic.Op.leSub q12 q100 2) (Iff.mp (@RTrop.le _ _ _) (e t))
   have q377 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q378 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q308
   have q379 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q12) q358 q309 q362 q378 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q364 q377 q306
   have q381 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q362
   have q382 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q377 q381
   have q383 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q362 q49
   have q384 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q12) q309 q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q362 q378) q362 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q362 q49) q382 q383
   have q385 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q49
   have q386 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q364 q385
   have q392 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q377 q307 q306
   have q393 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q394 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q358
   have q395 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q12) q358 q309 q378 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q358 q393 q394
   have q396 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q358 q49
   have q397 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q12) q378 q49 q360 q358 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q358 q49) q395 q396
   have q399 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q400 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q399 q385
   have q404 := fun (q1 : ¬AlmostEq (Scale.v payScale) q8 q9) => have q19 := (fun (q17 : ¬Tropic.Cmp q12 (Scale.v payScale) q18 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q81 := (fun (q10 : ¬Tropic.Cmp q12 q13 q14 q16) =>
     have q73 := (Tropic.X.D.small q12 false q14 false q16 q71 q72 q10 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q24 (Tropic.X.D.donePos _ _ _ _ q73 q79) :) :); have q82 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q19) q24 :); have q139 := (fun (q137 : Tropic.Good q12 false false q56) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 (Tropic.Step.prod_right q12 q48 q56 q16 rfl q137) :);
     have q140 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q105 16 q27 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 15 q51 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 17 q56 31 rfl rfl) (Tropic.Op.divRow q12 q27 q25) q139 :);
     have q141 := (Tropic.Mag.plus _ _ _ _ q136 _ (Tropic.Mag.ofUnit _ _ q88 _ q140) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q111) _ q141 :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 20 q14 31 rfl rfl) (Classical.byContradiction q19) q24 q165 :); have q179 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q105 q88 _
     (@Tropic.Mag.ofMul q12 q105 q48 _ (@Tropic.spot_intro q12 q105 18 q48 31 rfl rfl) q56 _ (Tropic.spot_intro q12 q105 17 q56 31 rfl rfl) q16 _ (@Tropic.spot_intro q12 q105 19 q16 31 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q13 q14 q16
     (Classical.byContradiction q81) q82))) _ (Tropic.Mag.plus _ _ _ _ q166 _ q178) :); have q211 := (fun (q208 : Tropic.Good q12 false false q27) => have q209 := (Tropic.Step.prod_left q12 q27 q51 q56
     (Tropic.Op.divRow q12 q27 q25) q208 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 (Tropic.Step.prod_right q12 q48 q56 q16 rfl q209) :) :); have q236 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q105 16 q27 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (@And.left _ _ (@lip_size z qi1 m)) q211 q235 :); have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q187) _
     (Tropic.Mag.plus _ _ _ _ q207 _ q236) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 20 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 19 q16 31 rfl rfl) (Classical.byContradiction q81) q82
     (Tropic.Mag.twoMark q12 q88) :); have q293 := (fun (q291 : Tropic.Good q12 false false q48) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 (Tropic.Step.prod_left q12 q48 q56 q16 rfl q291) :); have q300 := (fun
     (q83 : Tropic.Cmp q12 q13 q48 q18) => have q294 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 18 q48 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) q83 q293 (Tropic.Mag.twoMark q12 q88) :);
     have q295 := (Tropic.Mag.plus _ _ _ _ q238 _ (Tropic.Mag.plus _ _ _ _ q290 _ q294) :); have q296 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q142 _ q179) _ (Tropic.Mag.plus _ _ _ _ q237 _ q295) :);
     have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q256 q24 _ q296 q297 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q127 q298) :) :); have q301 := (Tropic.X.D.small _ false _ false q18 _ (Tropic.X.NF.one q12) q300 :); have q314 := (Tropic.X.D.small _ false _ true q18 _ (Tropic.X.NF.one q12) q300 :); have q376 := (fun
     (q323 : Tropic.Cmp q12 q13 q48 q102) => have q324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 18 q48 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 24 q102 31 rfl rfl) q323 q293 (Tropic.Mag.twoMark q12 q88) :);
     have q370 := (fun (q325 : ¬Tropic.Cmp q12 q13 q102 q18) => have q326 := (Tropic.X.D.small _ true _ true q18 _ (Tropic.X.NF.one q12) q325 :); have q361 := (Tropic.X.D.plus q12 true q102 q358 q309 q360
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q326 q315) q357 q359 :); have q369 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos q12 true q102 q360 q361 q367) q368 :); (Tropic.Step.cmp_link _ _ _ _ q323 q293 q369 :) :);
     have q371 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q105 24 q102 31 rfl rfl) _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) (Classical.byContradiction q370) (Tropic.Step.cmp_link _ _ _ _ q323 q293)
     (Tropic.Mag.twoMark q12 q88) :); have q372 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q105 q88 _ q238 _ q290) _ (Tropic.Mag.plus _ _ _ _ q324 _ q371) :); have q373 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q142 _ q179) _ (Tropic.Mag.plus _ _ _ _ q237 _ q372) :); have q374 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q105 1 q18 31 rfl rfl) _ _
     (Tropic.spot_intro q12 q105 13 q96 31 rfl rfl) q256 q24 _ q373 (@Tropic.checked q12 q105 _ 31 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q374) :) :); have q380 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q367 q376) q379 :); have q390 := (fun (q313 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q100 q48)) => have q322 := (Tropic.X.D.good _ false q48 false _ _ q321
     (@Tropic.Op.maxComp q12 q48 _ q313) :); have q387 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q314 q315) (Tropic.X.D.plus _ _ _ _ _ _ q322 q380 q384) q386 :);
     have q388 := (Tropic.Step.prod_left q12 q48 q56 q16 rfl (Tropic.X.D.donePos _ _ _ _ q387 q50) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 q388 :) :); have q391 := (Tropic.X.D.good _ false q48 true _ _ q312
     (Classical.byContradiction q390) :); have q398 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q391 q392) (Tropic.X.D.small _ false _ false _ _ q367 q376) q397 :); have q401 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q301 q303) q398 q400 :); have q402 := (Tropic.Step.prod_left q12 q48 q56 q16 rfl (Tropic.X.D.donePos _ _ _ _ q401 q50) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q82 q402 :)
   exact Classical.byContradiction q404)

theorem canvas_tray : Nonempty (Canvas p.pool (d.tray I).carrier) :=
  ⟨(p.canvas.pow I).prod ((p.canvas.pow I).prod d.has_canvas.some)⟩

/-- Full layout: offer tariff on tray with desired coefficients, legally
  for a family of tilts. -/
theorem layout (ci : hcard I = EjN 21)
    (τ : T → z.G.R) (hτ : Legal τ) (ht : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    ∃ (r : z.G.R) (s w : T → z.G.R), Legal s ∧ Legal w ∧
      (∀ t, d.Numbers (τ t) r (s t) (w t)) ∧
      Offer p.pool (d.tray I) (fun t => d.tariff r (s t) (w t)) := by
  let u (x : d.Trial) := x.1
  let v (x : d.Trial) := x.2.1
  let k (x : d.Trial) := x.2.2
  obtain ⟨E,he,be,re⟩ := d.edge_count
  obtain ⟨L,hl,cl,s,hs,es,ol⟩ :=
    d.column u _ be τ hτ (fun t => by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := Scale.R.val (τ t)
                                       have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q3
                                       have q8 := Tropic.Step.cmp_link q5 (Scale.v payScale) (Ej 14) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                       let q9 : (Tropic.Basis q5) := { base := 5, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Ej 14) fun h => q2) }
                                       let q10 := Tropic.Mag.join q5 (Ej 0) (Scale.v payScale)
                                       have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q10)
                                       have q12 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 1 (Ej 14) 5 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 q6 5 rfl rfl) (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                       have q13 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                       have q14 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0 q6 5 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 (Ej 14) 5 rfl rfl) q7 q8 _ q12 q13
                                       let q17 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2
                                       have q18 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q2))
                                       have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q27 := Iff.mp (@RTrop.le z.G (τ t) 1) (And.right (ht t))
                                       have q28 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 1)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) q27
                                       have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                       let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q30
                                       have q32 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q31
                                       have q33 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q29 q32
                                       have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q6) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.one q5) q33
                                       have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q36 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                       have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q29 q35 q36
                                       have q38 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q34 q28) q37
                                       have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30)
                                       have q40 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q29 q39
                                       have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q45 := Tropic.Step.zero q5
                                       have q46 := Tropic.X.NF.sub q5 q45 q2 q17 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q30) (Tropic.Op.subRow q5 q45 q2) rfl
                                         (Tropic.X.NF.atom q5 q2) q42
                                       have q48 := Tropic.X.D.good q5 true q17 false q2 q31 (Tropic.X.NF.atom q5 q2) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ (ht t)))
                                       have q55 := fun (q1 : ¬Scale.Mod payScale q2) => have q21 := (fun (q19 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q2) => Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1 (@Iff.mp _ _
                                         (@Tropic.Op.eqZero q5 q2) q19) :); have q22 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (τ t)) (Iff.mpr q18 q21) :); have q24 := (fun (q16 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q17) => @Iff.mp _ (¬¬Grow
                                         (Scale.v z.G) 1 q17) (@Iff.refl _) q22 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q51 := (fun (q15 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q25 := (Tropic.X.D.small _ true _ true q6 _
                                         (Tropic.X.NF.one q5) q15 :); have q41 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q25 q26) q38 q40 :); have q43 := (Tropic.X.D.doneNeg _ _ _ _ _ q41 (Tropic.X.NF.atom q5 q2) q42 :);
                                         have q44 := (Tropic.X.D.good q5 true q17 true q2 q31 (Tropic.X.NF.atom q5 q2) q43 :); have q47 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q44 q35) q46 :);
                                         have q49 := (Tropic.Step.sign_zero _ _ q47 (Tropic.X.D.doneNeg _ _ _ _ _ q48 q46 q35) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q8 q49 :) :);
                                         have q52 := (Tropic.Mag.weak q5 q9 q10 (Tropic.Step.two q5) q2 (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.spot_intro q5 q9 2 q2 5 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 5 0))
                                         (Tropic.spot_intro q5 q9 0 q6 5 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1) (Tropic.Mag.twoMark q5 q10) :);
                                         have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0 q6 5 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 5 rfl rfl) q1 q8 _ q52 (@Tropic.checked q5 q9 _ 5 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q14 q53) :)
                                       exact Classical.byContradiction q55))
  obtain ⟨R,hr,cr,w,hw,ew,oo⟩ :=
    d.column v (hcard E + hcard (Cells p)) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _ _
                                                let q2 : (Hy ℝ) := hnatCast (hcard E + hcard (Cells p))
                                                have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Ej 5
                                                let q7 := Tropic.Step.one q5
                                                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q3
                                                have q9 := Tropic.Step.cmp_link q5 (Scale.v compileScale) q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                let q10 := Ej 14
                                                let q11 := Ej 16
                                                let q12 := Ej 19
                                                let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) q10) q11) q12) (Scale.v (EjS 20))
                                                have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
                                                have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                let q17 := Tropic.Step.cost q5 q10
                                                let q18 := Tropic.Step.cost q5 q11
                                                let q19 := Tropic.Step.cost q5 q12
                                                let q20 : (Hy ℝ) := hnatCast (hcard (Cells p))
                                                let q21 : (Hy ℝ) := hnatCast (hcard E)
                                                let q22 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => q17) fun h => q11))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q18) (Tropic.fork q5 7
                                                  (fun h => q12) fun h => q19)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Ej 20) fun h => q2) (Tropic.fork q5 11 (fun h => q20) fun h => q21))) }
                                                have q23 := Tropic.spot_intro q5 q22 2 (Tropic.Step.cost q5 q6) 7 rfl rfl
                                                let q24 := Tropic.Step.two q5
                                                have q25 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q22 1 q6 7 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q13)
                                                have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q23 q16) _ q25
                                                have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 7 rfl rfl))) _ q26
                                                have q28 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 1))))))) 7 rfl rfl
                                                have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 7 rfl rfl) q8 q9 _ q27 q28
                                                have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl)
                                                have q31 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q17 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q10 q15)
                                                have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
                                                have q33 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q10 q7) (@Iff.refl _) q32
                                                have q34 := Tropic.Mag.weak q5 q22 q13 q24 q10 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q22 3 q10 7 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 7 4))
                                                  (Tropic.spot_intro q5 q22 4 q17 7 rfl rfl) (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q5 q13)
                                                have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q30) _ (Tropic.Mag.plus _ _ _ _ q31 _ q34)
                                                have q36 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 3))))))) 7 rfl rfl
                                                have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q10 7 rfl rfl) q33 q9 _ q35 q36
                                                have q38 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q18 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q11 (Tropic.Mag.leftMark _ _ _ _ q14))
                                                have q39 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
                                                have q40 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q7) (@Iff.refl _) q39
                                                have q41 := Tropic.Mag.weak q5 q22 q13 q24 q11 (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q5 q22 5 q11 7 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 7 6))
                                                  (Tropic.spot_intro q5 q22 6 q18 7 rfl rfl) (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5 q13)
                                                have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q30) _ (Tropic.Mag.plus _ _ _ _ q38 _ q41)
                                                have q43 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 5))))))) 7 rfl rfl
                                                have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q11 7 rfl rfl) q40 q9 _ q42 q43
                                                have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q37) q44
                                                have q46 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 8 q19 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q12 q14)
                                                have q47 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 19 rfl)
                                                have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q12 q7) (@Iff.refl _) q47
                                                have q49 := Tropic.Mag.weak q5 q22 q13 q24 q12 (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.spot_intro q5 q22 7 q12 7 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 7 8))
                                                  (Tropic.spot_intro q5 q22 8 q19 7 rfl rfl) (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q5 q13)
                                                have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q30) _ (Tropic.Mag.plus _ _ _ _ q46 _ q49)
                                                have q51 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 7 7))))))) 7 rfl rfl
                                                have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 7 q12 7 rfl rfl) q48 q9 _ q50 q51
                                                have q53 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
                                                have q54 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Ej 20) q7) (@Iff.refl _) q53
                                                have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 9 (Ej 20) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                                  (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.rightMark q5 q13 _ _ (Tropic.Mag.rootMark q5 q13))
                                                have q56 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 9))))) 7 rfl rfl
                                                have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 (Ej 20) 7 rfl rfl) q54 q9 _ q55 q56
                                                have q58 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q52) q57
                                                let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q67
                                                have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q71 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q73 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q71
                                                have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q67) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q71)
                                                have q77 := Cash.NSARules.nat_add (hcard E) (hcard (Cells p))
                                                let q78 := q21 + q20
                                                have q79 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q68 q73
                                                let q80 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q68 q73
                                                have q81 := Tropic.X.NF.add q5 q21 q20 q78 q68 q73 q80 (@Eq.refl (Hy ℝ) q78) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q20) q79
                                                have q82 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q67
                                                have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                                have q84 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q71
                                                have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                have q86 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q83 q85 q79
                                                have q87 := Tropic.X.NF.scale q5 q78 q2 q80 q80 0 1 0 0 (@Eq.refl Bool true) (Tropic.Op.aliasEq q5 q2 q78 q77) q81 q86
                                                have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q88 q89 q90
                                                have q100 := fun (q1 : ¬Scale.Mod (EjS 20) q2) => have q66 := (fun (q60 : Tropic.Cmp q5 q24 q2 q21) => have q61 := (Tropic.Step.cmp_link _ _ _ _ q60 (Tropic.Step.cmp_z q5 (Scale.v
                                                  (EjS 20)) q2 q7 q1) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 12 q21 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) be q61
                                                  (@Tropic.Mag.rightMark q5 q13 _ _ (Tropic.Mag.rootMark q5 q13)) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q2 7 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q22 12 q21 7 rfl rfl) q60 (Tropic.Step.cmp_z q5 (Scale.v (EjS 20)) q2 q7 q1) (Tropic.Mag.twoMark q5 q13) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 10 q2 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) (@Tropic.checked q5 q22 _ 7 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q64) :) :); have q69 := (Tropic.X.D.small q5 true q2 true q21 q68 (Tropic.X.NF.atom q5 q21) q66 :); have q94 := (fun
                                                  (q59 : ¬Tropic.Cmp q5 q24 q2 q20) => have q74 := (Tropic.X.D.small q5 true q2 true q20 q73 (Tropic.X.NF.atom q5 q20) q59 :); have q76 := (Tropic.X.D.plus _ _ _ _ _ _
                                                  (Tropic.X.D.negate _ _ _ _ _ q69 q70) (Tropic.X.D.negate _ _ _ _ _ q74 q72) q75 :); have q92 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard E + hcard (Cells p)))
                                                  (Tropic.X.D.doneNeg _ _ _ _ _ q76 q87 q91) :); (Tropic.Step.cmp_z q5 (Scale.v (EjS 20)) q2 q7 q1 q92 :) :); have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94)
                                                  (Tropic.Step.cmp_z q5 (Scale.v (EjS 20)) q2 q7 q1) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 11 q20 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl)
                                                  (@cell_budget _ qi1 m p) q95 (@Tropic.Mag.rightMark q5 q13 _ _ (Tropic.Mag.rootMark q5 q13)) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q2 7 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q22 11 q20 7 rfl rfl) (Classical.byContradiction q94) (Tropic.Step.cmp_z q5 (Scale.v (EjS 20)) q2 q7 q1) (Tropic.Mag.twoMark q5 q13) :);
                                                  have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q22 10 q2 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q96 _ q97)
                                                  (@Tropic.checked q5 q22 _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q98) :)
                                                exact Classical.byContradiction q100))
      (fun t => τ t + d.rate / d.denom) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (hτ J) ‹Plot x›)) (legal_auto (rate d / denom d) J)) (fun t => by
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _ _
         have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
         let q5 := Ej 5
         let q6 := Tropic.Step.one q4
         have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q2
         have q8 := Tropic.Step.cmp_link q4 (Scale.v compileScale) q5 q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
         let q9 := Scale.R.val (τ t)
         let q10 := q9 + Scale.R.val (rate d / denom d)
         let q11 := Tropic.Op.sub q4 q9 q6
         let q12 := Scale.R.val (rate d)
         let q13 := Scale.R.val (denom d)
         let q14 := q12 / q13
         let q15 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 14) fun h =>
           q10) (Tropic.fork q4 5 (fun h => q11) fun h => q14)) }
         have q16 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q5) 7 rfl rfl
         let q17 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v payScale)
         have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
         have q19 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q18)
         let q20 := Tropic.Step.two q4
         have q21 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q15 1 q5 7 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 q17)
         have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q19 _ q21)
         have q23 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
         have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 7 rfl rfl) q7 q8 _ q22 q23
         have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
         have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 14) q6) (@Iff.refl _) q25
         have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 (Ej 14) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.rightMark q4 q17 _ _
           (Tropic.Mag.rootMark q4 q17))
         have q28 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
         have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (Ej 14) 7 rfl rfl) q26 q8 _ q27 q28
         let q35 := Tropic.Op.inv q4 q13
         let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q35 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
         have q37 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q36
         have q38 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q12 _ _ _ 1 q37
         have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
         have q40 := Tropic.X.NF.mul _ q12 _ q14 _ _ _ (Tropic.Op.divRow q4 q12 q13) (Tropic.X.NF.atom q4 q12) (Tropic.X.NF.atom q4 q35) q39
         let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 1 q36)
         have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
         have q52 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q51
         have q53 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q50 q52
         have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q9 q6) (Tropic.X.NF.atom q4 q9) (Tropic.X.NF.one q4) q53
         have q55 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q48 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q51)
         have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q58 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q57 q52
         have q59 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q51 q48
         have q60 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q51) q48
           (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q51 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q51 q48) q58 q59
         have q67 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
         have q71 := fun (q66 : Tropic.Good q4 false false q13) => have q68 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q35 rfl false false) q66 :); have q69 := (Iff.mp (Tropic.Step.inv_good q4 q13 q35 rfl true true)
           (Tropic.Step.of_zero _ _ true q68) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q13) q67 q69 :)
         have q75 := fun (q73 : ¬Tropic.Good q4 true false q35) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q13) q67 (@Iff.mp _ _
           (Tropic.Step.inv_good q4 q13 q35 rfl true true) (@Tropic.Step.sign_cover q4 q35 q73))
         have q76 := Iff.mp (Tropic.Step.inv_good q4 q13 q35 rfl true false) (Classical.byContradiction q75)
         have q78 := @Iff.mp _ (Tropic.Good q4 true false q9) (@RTrop.le z.G 0 (τ t)) (And.left (ht t))
         have q79 := Tropic.X.D.good _ _ q11 _ _ q51 (Tropic.X.NF.atom q4 q9) q78
         have q80 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q51
         let q82 := Tropic.Op.mul q4 q13 q11
         have q84 := Iff.mp (@RTrop.le z.G (τ t) 1) (And.right (ht t))
         have q85 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val z.G 1)) (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q9 q6) q84
         have q86 := Tropic.Step.prod_sign _ _ _ q82 (@Eq.refl (Hy ℝ) q82) _ _ q76 q85
         have q92 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (τ t + rate d / denom d))) => have q33 := (fun (q31 : Tropic.Cmp q4 q20 q10 q6) => have q32 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q29)
           (@Tropic.Mag.forceOut q4 q15 q17 _ q6 _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q4 q15 q17 q20 q10 _ (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) q6 _
           (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) q31 (@Tropic.Step.cmp_z q4 _ q10 q6 q1) (Tropic.Mag.twoMark q4 q17)) (@Tropic.checked q4 q15 _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q32 :) :);
           have q34 := (Tropic.X.D.small _ false _ false q6 _ (Tropic.X.NF.one q4) q33 :); have q42 := (Tropic.Step.cmp_z q4 (Scale.v payScale) q10 q6 q1 :); have q47 := (fun (q41 : Tropic.Cmp q4 q20 q10 q14) =>
           have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 q14 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) (@rate_size _ qi1 m p d) (Tropic.Step.cmp_link _ _ _ _ q41 q42) (@Tropic.Mag.rightMark q4 q17 _ _
           (Tropic.Mag.rootMark q4 q17)) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q14 7 rfl rfl) q41 q42 (Tropic.Mag.twoMark q4 q17) :);
           have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q4 q15 _ 7 rfl
           (@Eq.refl Bool true)) :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q29) q45 :); (Tropic.Mag.finish _ _ q46 :) :); have q49 := (Tropic.X.D.small q4 false q10 false q14 q48 q40 q47 :);
           have q63 := (fun (q30 : ¬Tropic.Cmp q4 q20 q10 q11) => have q56 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.small _ false _ false _ _ q54 q30) q55 :); have q61 := (Tropic.X.D.donePos _ _ _ _
           (Tropic.X.D.plus _ _ _ _ _ _ q34 q56 q60) (@Tropic.X.NF.add q4 q9 q14 q10 q51 q48 _ rfl (Tropic.X.NF.atom q4 q9) q40 q59) :); (Tropic.Step.cmp_z q4 (Scale.v payScale) q10 q6 q1 q61 :) :);
           have q64 := (Tropic.Mag.weak q4 q15 q17 q20 q10 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q4 q15 5 q11 7 rfl rfl)
           (Classical.byContradiction q63) q42 (Tropic.Mag.twoMark q4 q17) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q42 :); have q88 := (fun (q65 : ¬Tropic.Cmp q4 q20 q11 q6) =>
           have q77 := (Tropic.X.D.small _ true _ true q6 _ (Tropic.X.NF.one q4) q65 :); have q81 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q77 q57) q79 q80 :); have q83 := (Tropic.Step.prod_sign _ _ _ q82 rfl _ _ q76
           (Tropic.X.D.donePos _ _ _ _ q81 q54) :); (Tropic.Step.prod_nz q4 q13 q11 q82 (@Eq.refl (Hy ℝ) q82) q71 q72 (Tropic.Step.sign_zero _ _ q83 q86) :) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q4 q15 5 q11 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) (Classical.byContradiction q88) q72 (Tropic.Mag.twoMark q4 q17) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q4 q15 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q10 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q64 _ q89) (@Tropic.checked q4 q15 _ 7 rfl (@Eq.refl Bool true)) :);
           have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q29) q90 :); (Tropic.Mag.finish _ _ q91 :)
         exact Classical.byContradiction q92))
  let ux := p.MoldV u
  let vy := p.MoldV v
  have x : (ux.pow I).Folds ((ux.pow L).prod (ux.pow E)) :=
    (Mold.Folds.rename ux (I:=I) (J:=UnionObj L E) (by rw [ci,card_union (z:=z),cl])).trans
      (.split ..)
  have y : (vy.pow I).Folds ((vy.pow E).prod ((vy.pow R).prod (vy.pow (Cells p)))) := by
    refine (Mold.Folds.rename vy (J:=UnionObj E (UnionObj R (Cells p))) ?_).trans
        ((Mold.Folds.split ..).trans (.prod (.refl _) (.split ..)))
    rw [ci,card_union (z:=z),card_union (z:=z),add_left_comm,cr]
  have y' := (y.prod (.refl (d.moldBin k))).trans ((Mold.Folds.assoc ..).trans
    (.prod (.refl _) (.assoc ..)))
  have f := (x.prod y').trans ((Mold.Folds.assoc ..).trans
    (.prod (.refl _) (.unassoc ..)))
  have g := (ol.prod ((edge_offer E u v).prod (oo.prod (d.tube_offer v k)))).via
    f d.canvas_tray.some
  refine ⟨_,s,w,hs,hw,fun t => ⟨re,es t,ew t⟩,?_⟩
  convert g using 1
  funext t a
  simp only [tariff,ask,u,v,k]
  ring
