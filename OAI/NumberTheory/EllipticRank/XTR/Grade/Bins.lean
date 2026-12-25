-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Loss

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Spacing h on [a,b]; n thresholds and k shifts. -/
structure Bins (G : Scale) where
  n : ℕˢ
  k : ℕˢ
  a : ℝˢ
  h : ℝˢ
  mn : G.Mod n
  mk' : G.Mod k
  ma : G.Mod a
  mh : G.Mod h
  pos : 0 < k
  nn : 0 ≤ h

namespace Bins
variable (g : Bins G)

abbrev Row := HFin (g.n+1)
abbrev Shift := HFin g.k

instance : G.Small g.Row := Scale.small_hFin (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Hy ℝ) := hnatCast g.n + 1
                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                             let q6 := Tropic.Step.one q5
                                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                             let q10 := Tropic.Step.two q5
                                                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast g.n) }) 2 (hnatCast g.n) 7 rfl rfl
                                                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast g.n) }) 0 q6 7 rfl rfl
                                                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast g.n) }) 1 q2 7 rfl rfl
                                                             have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                             have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                             have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast g.n) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                             have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _
                                                               (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun
                                                               (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast g.n)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18)
                                                               (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                               (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                               (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (@mn G g) q22 (Tropic.Mag.rootMark q5
                                                               (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                                               (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                             exact Classical.byContradiction q27))
instance : G.Small g.Shift := Scale.small_hFin g.mk'
instance : Nonempty g.Row := by (suffices q0 : ∀ (capture : ℕ), Nonempty (Fin (capture + 1)) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _
                                      (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :);
                                      have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (g.n + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      Fin ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_nonempty (Row g) _ q6) (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                    exact Transfer.doneClose _ _ q11); intro capture); infer_instance
instance : Nonempty g.Shift := by
  have a := g.pos; (suffices q0 : ∀ (capture : ℕ), 0 < capture → Nonempty (Fin capture) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun
                         (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                         have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty (Shift g) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ g.k q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :);
                         (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ a _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                       exact Transfer.doneClose _ _ q15); clear a; intro capture a)
  exact ⟨⟨0,a⟩⟩

/-- Right end. -/
def b := g.a + g.n * g.h
/-- Width allocated to one shift. -/
def error := g.h / g.k

def ht := G.res' g.h g.mh

theorem mb : G.Mod g.b := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (Hy ℝ) := hnatCast g.n
                                        let q3 := q2 * g.h
                                        let q4 := g.a + q3
                                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                        let q8 := Tropic.Step.one q7
                                        have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                        let q11 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q4) fun h => q2)) (Tropic.fork q7 3 (fun h => g.h) (Tropic.fork q7 4
                                          (fun h => q3) fun h => g.a)) }
                                        have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl)
                                        have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
                                        let q15 := Tropic.Step.two q7
                                        have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 5 g.a 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) (@Eq.refl (NSA.Obj.El
                                          (fixed ℝ)) q4)
                                        have q17 := Tropic.Lin.rzNeg q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) q16
                                        have q44 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
                                        have q46 := fun (q1 : ¬Scale.Mod G q4) => have q23 := (fun (q18 : Tropic.Cmp q7 q15 q4 g.a) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :);
                                          have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 5 g.a 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl) (@ma G g) q19 (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                                          have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 g.a 13 rfl rfl) q18 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1)
                                          (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) q1 q10 _
                                          (Tropic.Mag.plus _ _ _ _ q20 _ q21) (@Tropic.checked q7 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                          (Tropic.spot_intro q7 q11 5 g.a 13 rfl rfl) q23 :); have q29 := (fun (q14 : ¬Tropic.Cmp q7 q15 q4 q3) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                          (Tropic.spot_intro q7 q11 4 q3 13 rfl rfl) q14 :); have q26 := (Tropic.Lin.plus q7 q11 false q4 (Tropic.Pack.spot (Nat.pow 13 5)) q24 (Tropic.Pack.spot (Nat.pow 13 4)) q25 :);
                                          have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q17) _ q26 :); (Tropic.Lin.finish q7 q11 false q4 false (Tropic.Pack.spot (Nat.pow 13 1))
                                          (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) q27 0 (@Tropic.checked q7 q11 _ 13 rfl rfl)
                                          (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :);
                                          have q31 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q11 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 3 g.h 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q3 13 rfl rfl) (@Eq.refl (NSA.Obj.El
                                          (fixed ℝ)) q3) q30 :); have q32 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q31 :); have q35 := (fun (q33 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
                                          (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Step.prod_left q7 q2 g.h q3 rfl q33) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 2 q2 13 rfl rfl) _ _
                                          (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl) (@mn G g) q35 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q39 := (fun (q37 : Tropic.Good q7 false false g.h) => Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction q29) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Step.prod_right q7 q2 g.h q3 rfl q37) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q7 q11 3 g.h 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl) (@mh G g) q39 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 q3 13 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Mag.twoMark q7
                                          (Scale.v G)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q32) _ q42 :);
                                          have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q4 13 rfl rfl) q1 q10 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :)
                                        exact Classical.byContradiction q46)
theorem ab : g.a ≤ g.b := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        let q4 := Tropic.Op.sub q3 g.a (g.a + hnatCast g.n * g.h)
                                        have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => g.a) fun h => hnatCast g.n * g.h) (Tropic.fork q3 2 (fun h => g.a + hnatCast g.n * g.h) fun h =>
                                          q4) }) 0 g.a 9 rfl rfl
                                        have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => g.a) fun h => hnatCast g.n * g.h) (Tropic.fork q3 2 (fun h => g.a + hnatCast g.n * g.h) fun h =>
                                          q4) }) 1 (hnatCast g.n * g.h) 9 rfl rfl
                                        have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => g.a) fun h => hnatCast g.n * g.h) (Tropic.fork q3 2 (fun h => g.a + hnatCast g.n * g.h) fun h =>
                                          q4) }) 2 (g.a + hnatCast g.n * g.h) 9 rfl rfl
                                        have q8 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (g.a + hnatCast g.n * g.h)
                                        have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q8)
                                        have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 _ _ q5 (@Tropic.Op.subRow q3 _ _))
                                        have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                        have q12 := Tropic.Step.prod_sign q3 (hnatCast g.n) g.h (hnatCast g.n * g.h) rfl false false (trop_hnatCast g.n) (@nn G g)
                                        have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Lin.ofGood _ _ _ q4 false _ _ q6 q12)
                                        have q17 := fun (q1 : ¬g.a ≤ g.a + hnatCast g.n * g.h) => have q15 := (fun (q14 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q14) :);
                                          (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => g.a) fun h => hnatCast g.n * g.h) (Tropic.fork q3 2 (fun h => g.a + hnatCast g.n * g.h) fun h =>
                                             q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) (Tropic.Pack.spot (Nat.pow 9 1))) q13 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                        exact Classical.byContradiction q17)
theorem k_ge : (1:ℝˢ) ≤ g.k := by
  have h := g.pos; (suffices q0 : ∀ (capture : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) capture → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1)
                      (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast capture) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q17 := (fun
                         (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                         have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage)
                         (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.k) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast g.k) _ (fun i => Nat.cast (q2
                         (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 _ (q8 q14)) :);
                         (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                       exact Transfer.doneClose _ _ q19); clear h; intro capture h); exact_mod_cast h
theorem me : G.Mod g.error := by unfold error; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 : (Hy ℝ) := hnatCast g.k
                                                let q3 := g.h / q2
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                let q7 := Tropic.Op.inv q6 q2
                                                let q9 := Tropic.Step.one q6
                                                let q16 := Tropic.Op.sub q6 q9 q2
                                                let q17 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q3) fun h => q2)) (Tropic.fork q6 3 (fun h => q7)
                                                  (Tropic.fork q6 4 (fun h => g.h) fun h => q16)) }
                                                have q24 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q9 q2) (@k_ge G g)
                                                have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q17 5 q16 13 rfl rfl) q24
                                                have q29 := fun (q22 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q9 q2) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q2 13 rfl rfl) q22 :);
                                                  have q26 := (Tropic.Lin.plus q6 q17 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q25 :);
                                                  have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q9 _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 5 q16 13 rfl rfl) q2 _
                                                  (Tropic.spot_intro q6 q17 2 q2 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q2))) _ q26 :);
                                                  (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q27 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                have q33 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
                                                have q35 := fun (q1 : ¬Scale.Mod G q3) => have q10 := (fun (q4 : Tropic.Good q6 false false g.h) => have q8 := (Tropic.Step.prod_left q6 g.h q7 q3 (Tropic.Op.divRow q6 g.h q2) q4 :);
                                                  (Tropic.Step.cmp_z q6 (Scale.v G) q3 q9 q1 q8 :) :); have q11 := (Tropic.Step.cmp_link q6 (Scale.v G) g.h q9 (@mh G g) q10 :); have q15 := (fun (q12 : Tropic.Good q6 false false q2) =>
                                                  have q13 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q7 rfl false false) q12 :); have q14 := (Tropic.Step.prod_right _ g.h _ q3 (Tropic.Op.divRow q6 g.h q2) q13 :); (Tropic.Step.cmp_z q6
                                                  (Scale.v G) q3 q9 q1 q14 :) :); have q18 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q7 13 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                  (fixed ℝ)) q7) q15 :); have q19 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
                                                  (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 13 rfl rfl))) _ q19 :); have q21 := (Tropic.Mag.weak q6 q17 (Scale.v G) (Scale.v G) g.h (Tropic.Pack.spot (Nat.pow 13 4))
                                                  (Tropic.spot_intro q6 q17 4 g.h 13 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) (@mh G g) q10 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                                  have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q2 13 rfl rfl) (Classical.byContradiction q29) q11 (Tropic.Mag.twoMark q6
                                                  (Scale.v G)) :); have q31 := (Tropic.Mag.plus q6 q17 (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q21
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _
                                                  (@Tropic.Mag.ofMul q6 q17 _ _ (@Tropic.spot_intro q6 q17 4 _ 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 3 q7 13 rfl rfl) q3 _ (@Tropic.spot_intro q6 q17 1 q3 13 rfl rfl)
                                                  (Tropic.Op.divRow q6 g.h q2) (@Tropic.Step.cmp_z q6 _ q3 q9 q1))) _ q31 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q9 13 rfl rfl) _ _
                                                  (Tropic.spot_intro q6 q17 1 q3 13 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32) q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                exact Classical.byContradiction q35)
def err := G.res' g.error g.me

theorem ht_nn : 0 ≤ g.ht := by unfold ht; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @mh G g
                                           let q3 := Scale.res' G g.h q2
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Scale.R.val (Scale.res G g.h)
                                           let q8 := g.h - q7
                                           let q9 := Tropic.Step.one q6
                                           let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val q3)
                                           let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q9) fun h => q10)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4
                                             (fun h => g.h) fun h => Tropic.Step.zero q6)) }
                                           have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 g.h 9 rfl rfl)
                                             (Tropic.Op.subRow q6 g.h q7)
                                           have q13 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q11 4 g.h 9 rfl rfl) (@nn G g)
                                           let q25 := Tropic.Step.two q6
                                           have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q2)
                                           have q38 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q10 _ (Tropic.spot_intro q6 q11 2 q10 9 rfl rfl) q7 _
                                             (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 9 rfl rfl) (@Tropic.Op.subRow q6 _ q7)))
                                           have q39 := Tropic.spot_intro q6 q11 5 (Tropic.Step.zero q6) 9 rfl rfl
                                           have q47 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                           have q49 := fun (q1 : ¬0 ≤ q3) => have q18 := (fun (q17 : Tropic.Good q6 true false q7) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q3) q17) :); have q20 := (fun (q4 : ¬Tropic.Promo q6 true q7 q8) =>
                                             have q14 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) q4 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q13 (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9 0))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) _ q15 :); (Tropic.Lin.finish q6 q11 true q7 false (Tropic.Pack.spot
                                             (Nat.pow 9 3)) (@Tropic.spot_intro q6 _ 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q16 0 (@Tropic.checked q6 q11 _ 9 rfl rfl) q18 :) :);
                                             have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :); have q24 := (fun (q22 : Tropic.Good q6 false false q7) => have q23 := (@Iff.mpr _ (Tropic.Good q6 true false q7)
                                             (@RTrop.le G 0 q3) (Tropic.Step.of_zero q6 q7 false q22) :); (q1 q23 :) :); have q30 := (fun (q27 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) (Scale.R.val q3)) =>
                                             have q28 := (Tropic.Step.of_zero q6 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q7) q27) :); have q29 := (@Iff.mpr _ (Tropic.Good q6 true false q7) (@RTrop.le G 0 q3) q28 :); (q1 q29 :) :);
                                             have q31 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr (@Iff.refl _) q30) :); have q33 := (fun (q26 : ¬Tropic.Cmp q6 (Scale.v G) q9 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10)
                                             (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q10 9 rfl rfl)
                                             (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q36 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) _ _
                                             (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) q21 q24 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33)
                                             (Tropic.Step.cmp_z _ _ _ _ q34) :); have q44 := (fun (q37 : ¬Tropic.Cmp q6 q25 q10 q7) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) q37 :);
                                             have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q39 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q40 :);
                                             (Tropic.Lin.finish q6 q11 false q10 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q6 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                             (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0 (@Tropic.checked q6 q11 _ 9 rfl rfl) q42 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q6 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) (Classical.byContradiction q44) q42 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                             have q46 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q36 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) _ _
                                             (Tropic.spot_intro q6 q11 1 q9 9 rfl rfl) q34 (Tropic.Step.cmp_link _ q25 _ _ q21 q24) _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                           exact Classical.byContradiction q49)
theorem err_nn : 0 ≤ g.err := by unfold err error; (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast g.k
                                                    let q3 := g.h / q2
                                                    have q4 := @me G g
                                                    let q5 := Scale.res' G q3 q4
                                                    have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                    let q9 := Tropic.Step.one q8
                                                    let q11 := Scale.R.val (Scale.res G q3)
                                                    let q16 := Tropic.Op.inv q8 q2
                                                    let q19 := q3 - q11
                                                    let q20 := Scale.R.val q5
                                                    let q21 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q20
                                                    let q22 := Tropic.Op.sub q8 q9 q2
                                                    let q23 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q19) fun h => q9) (Tropic.fork q8 2 (fun h => q21) (Tropic.fork q8 3
                                                                                       (fun h => q11) fun h => q3))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => g.h) fun h => q2) (Tropic.fork q8 7 (fun h => q16) (Tropic.fork q8 8
                                                      (fun h => q22) fun h => Tropic.Step.zero q8))) }
                                                    let q27 := Tropic.Step.two q8
                                                    have q29 := @Iff.mp (1 ≤ q2) (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 q9 q2) (@k_ge G g)
                                                    have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q23 8 q22 13 rfl rfl) q29
                                                    have q34 := fun (q26 : ¬Tropic.Cmp q8 q27 q9 q2) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 6 q2 13 rfl rfl) q26 :);
                                                      have q31 := (Tropic.Lin.plus q8 q23 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q30 :);
                                                      have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ q9 _ (@Tropic.Lin.radd q8 q23 q22 _ (@Tropic.spot_intro q8 q23 8 q22 13 rfl rfl) q2 _
                                                      (Tropic.spot_intro q8 q23 6 q2 13 rfl rfl) q9 _ (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) (@Tropic.Op.subRow q8 q9 q2))) _ q31 :);
                                                      (Tropic.Lin.finish q8 q23 true q9 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) q32 0 (@Tropic.checked q8 q23 _ 13 rfl rfl) (Tropic.Step.pos_one q8) :)
                                                    have q46 := Iff.mpr (Tropic.Step.inv_good q8 q2 q16 rfl true false) (trop_hnatCast g.k)
                                                    have q47 := Tropic.Step.prod_sign q8 g.h q16 q3 (Tropic.Op.divRow q8 g.h q2) false false (@nn G g) q46
                                                    have q48 := Tropic.Lin.ofGood _ _ _ q11 false _ _ (Tropic.spot_intro q8 q23 4 q3 13 rfl rfl) q47
                                                    have q68 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q21 _ (Tropic.spot_intro q8 q23 2 q21 13 rfl rfl) q11 _
                                                      (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 9 _ 13 rfl rfl) (@Tropic.Op.subRow q8 _ q11)))
                                                    have q69 := Tropic.spot_intro q8 q23 9 (Tropic.Step.zero q8) 13 rfl rfl
                                                    have q77 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                    have q79 := fun (q1 : ¬0 ≤ q5) => have q13 := (fun (q10 : Tropic.Good q8 false false q11) => have q12 := (@Iff.mpr _ (Tropic.Good q8 true false q11) (@RTrop.le G 0 q5)
                                                      (Tropic.Step.of_zero q8 q11 false q10) :); (q1 q12 :) :); have q14 := (Tropic.Step.cmp_link q8 (Scale.v G) q11 q9 (@Scale.R.mod G (Scale.res G q3)) q13 :);
                                                      have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q14 :); have q36 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q23 6 q2 13 rfl rfl) _ _
                                                      (Tropic.spot_intro q8 q23 7 q16 13 rfl rfl) rfl q35 :); have q37 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q36) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q23 6 q2 13 rfl rfl) (Classical.byContradiction q34) q14 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q42 := (fun
                                                      (q6 : ¬Tropic.Cmp q8 (Scale.v G) q3 q9) => have q18 := (fun (q15 : Tropic.Good q8 false false g.h) => have q17 := (Tropic.Step.prod_left q8 g.h q16 q3
                                                      (Tropic.Op.divRow q8 g.h q2) q15 :); (Tropic.Step.cmp_z _ _ _ _ q6 q17 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 5 g.h 13 rfl rfl) _ _
                                                      (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) (@mh G g) q18 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _
                                                      (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q9 13 rfl rfl))) _ q24 :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q23 _ _ (@Tropic.Mag.ofMul q8 q23 _ _
                                                      (Tropic.spot_intro q8 q23 5 g.h 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q23 7 q16 13 rfl rfl) q3 _ (@Tropic.spot_intro q8 q23 4 q3 13 rfl rfl) (Tropic.Op.divRow q8 g.h q2)
                                                      (@Tropic.Step.cmp_z q8 _ q3 q9 q6))) _ q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q37 _ q39) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (@Tropic.spot_intro q8 _ 1 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 q3 13 rfl rfl) q6 q14 _ q40 (@Tropic.checked q8 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :);
                                                      have q43 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q42) :); have q44 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q19) (@Iff.refl _) q43 :);
                                                      have q53 := (fun (q52 : Tropic.Good q8 true false q11) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q5) q52) :); have q55 := (fun (q45 : ¬Tropic.Promo q8 true q11 q19) =>
                                                      have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q19 13 rfl rfl) q45 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q48
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ q11 _ (@Tropic.Lin.radd q8 q23 q19 _
                                                      (@Tropic.spot_intro q8 q23 0 q19 13 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) q3 _ (@Tropic.spot_intro q8 q23 4 q3 13 rfl rfl) (@Tropic.Op.subRow q8 q3 q11))) _ q50 :);
                                                      (Tropic.Lin.finish q8 q23 true q11 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q51 0 (@Tropic.checked q8 q23 _ 13 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                                      (Classical.byContradiction q55) :); have q61 := (fun (q58 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q20) => have q59 := (Tropic.Step.of_zero q8 q11 false (@Iff.mp _ _
                                                      (@Tropic.Op.eqZero q8 q11) q58) :); have q60 := (@Iff.mpr _ (Tropic.Good q8 true false q11) (@RTrop.le G 0 q5) q59 :); (q1 q60 :) :); have q62 := (Tropic.Op.impApp _ _
                                                      (@Scale.R.gap G 0 q5) (Iff.mpr (@Iff.refl _) q61) :); have q64 := (fun (q57 : ¬Tropic.Cmp q8 (Scale.v G) q9 q21) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q21) (@Iff.refl _) q62 (@Iff.mpr _ _
                                                      (@Iff.refl _) q57) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q23 2 q21 13 rfl rfl)
                                                      (Classical.byContradiction q64) q14 (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q66 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) _ _
                                                      (Tropic.spot_intro q8 q23 0 q19 13 rfl rfl) q56 q13 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q14 :);
                                                      have q74 := (fun (q67 : ¬Tropic.Cmp q8 q27 q21 q11) => have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) q67 :);
                                                      have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Lin.ofGood _ _ false q21 true _ _ q69 rfl) (Tropic.Pack.spot (Nat.pow 13 3)) q70 :);
                                                      (Tropic.Lin.finish q8 q23 false q21 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q8 q23 2 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q71) 0 (@Tropic.checked q8 q23 _ 13 rfl rfl) q72 :) :);
                                                      have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 2 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q23 3 q11 13 rfl rfl) (Classical.byContradiction q74) q72
                                                      (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q66 _ q75) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q8 q23 0 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q9 13 rfl rfl) q44 (Tropic.Step.cmp_link _ q27 _ _ q56 q13) _ q76 q77 :); (Tropic.Mag.finish _ _ q78 :)
                                                    exact Classical.byContradiction q79)

/-- Reference center for slice j (continues constant beyond last slice). -/
def center (j : ℕˢ) := g.a + (min j g.n : ℕˢ) * g.h
/-- jth threshold, j=0,...,n−1. -/
def line (p : g.Shift) (j : ℕˢ) : ℝˢ :=
  g.a + j * g.h + hval p * g.error

theorem legal_center : Legal g.center := by unfold center; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.a) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (legal_auto Transfer.Prog.empty J) a) (legal_auto g.n J)))))) (legal_auto g.h J))))
theorem legal_line : Legal g.line := by unfold line; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.a) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) a_1))) (legal_auto g.h J_1)))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
  Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.k) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (legal_auto (error g) J_1))))

theorem center_mod (j) : G.Mod (g.center j) := by
  have : ((min j g.n : ℕˢ) : ℝˢ) ≤ g.n := by exact_mod_cast min_le_right j g.n
  unfold center; (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Hy ℝ) := hnatCast (min j g.n)
                  let q3 := q2 * g.h
                  let q4 := g.a + q3
                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                  have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                  let q10 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => q2) fun h => g.h)) (Tropic.fork q7 5
                    (Tropic.fork q7 4 (fun h => q3) fun h => hnatCast g.n) (Tropic.fork q7 6 (fun h => g.a) fun h => Tropic.Op.sub q7 q2 (hnatCast g.n))) }
                  have q11 := Tropic.spot_intro q7 q10 0 (Tropic.Step.one q7) 15 rfl rfl
                  have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                  let q14 := Tropic.Step.two q7
                  have q15 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q7 q10 _ (@Tropic.Lin.radd q7 q10 _ _ (@Tropic.spot_intro q7 q10 6 _ 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q10 4 q3 15 rfl rfl) q4 _
                    (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) rfl))
                  have q29 := Tropic.spot_intro q7 q10 5 (hnatCast g.n) 15 rfl rfl
                  have q31 := Tropic.spot_intro q7 q10 7 (Tropic.Op.sub q7 q2 (hnatCast g.n)) 15 rfl rfl
                  have q32 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (hnatCast g.n))) (Tropic.Op.leSub q7 q2 (hnatCast g.n)) this
                  have q47 := Tropic.Mag.ofUnit q7 q10 (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q12
                  have q55 := Tropic.checked q7 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
                  have q57 := fun (q1 : ¬Scale.Mod G q4) => have q17 := (Tropic.Step.cmp_z q7 (Scale.v G) q4 (Tropic.Step.one q7) q1 :); have q21 := (fun (q16 : Tropic.Cmp q7 q14 q4 g.a) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q7 q10 6 g.a 15 rfl rfl) _ _ q11 (@ma G g) (Tropic.Step.cmp_link _ _ _ _ q16 q17) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q10 6 g.a 15 rfl rfl) q16 q17 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _
                    (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q18 _ q19) (@Tropic.checked q7 q10 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :); have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro q7 q10 6 g.a 15 rfl rfl) q21 :); have q26 := (fun (q13 : ¬Tropic.Cmp q7 q14 q4 q3) => have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q10 4 q3 15 rfl rfl) q13 :);
                    have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q22 (Tropic.Pack.spot (Nat.pow 15 4)) q23 :); (Tropic.Lin.finish q7 q10 false q4 false (Tropic.Pack.spot (Nat.pow 15 1))
                    (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q24) 0 (@Tropic.checked q7 q10 _ 15 rfl rfl) q17 :) :);
                    have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q17 :); have q28 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q10 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q10 3 g.h 15 rfl rfl) _ _
                    (Tropic.spot_intro q7 q10 4 q3 15 rfl rfl) rfl q27 :); have q38 := (fun (q35 : Tropic.Good q7 true true q2) => have q36 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (min j g.n)) q35 :); (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q26) q17 (Tropic.Step.prod_left q7 q2 g.h q3 rfl q36) :) :); have q40 := (fun (q30 : ¬Tropic.Cmp q7 q14 q2 (hnatCast g.n)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q29 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :);
                    have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q10 _ q2 _ (@Tropic.Lin.radd q7 q10 _ _ (@Tropic.spot_intro q7 q10 7 _ 15 rfl rfl) _ _ q29 q2 _ (Tropic.spot_intro q7 q10 2 q2 15 rfl rfl)
                    (@Tropic.Op.subRow q7 q2 _))) _ q33 :); (Tropic.Lin.finish q7 q10 true q2 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q7 q10 2 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 15 7))))) q34 0 (@Tropic.checked q7 q10 _ 15 rfl rfl) q38 :) :); have q43 := (fun (q41 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q17
                    (Tropic.Step.prod_left q7 q2 g.h q3 rfl q41) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q11 (@mn G g) q44
                    (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q46 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q28 :); have q48 := (Tropic.Mag.plus _ _ _ _ q46 _ q45 :); have q51 := (fun (q49 : Tropic.Good q7 false false g.h) =>
                    Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q17 (Tropic.Step.prod_right q7 q2 g.h q3 rfl q49) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q10 3 g.h 15 rfl rfl) _ _ q11
                    (@mh G g) q51 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q7 q10 _ _ (@Tropic.Mag.weak q7 q10 _ q14 q4 _ (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) q3 _
                    (Tropic.spot_intro q7 q10 4 q3 15 rfl rfl) (Classical.byContradiction q26) q17 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q10 _ q14 q2 _ (Tropic.spot_intro q7 q10 2 q2 15 rfl rfl) _ _ q29
                    (Classical.byContradiction q40) q43 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) _ q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _
                    (Tropic.spot_intro q7 q10 1 q4 15 rfl rfl) q1 q9 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
                  exact Classical.byContradiction q57)
theorem center_step (j) : g.center j ≤ g.center (j+1) := by
  unfold center
  have : ((min j g.n : ℕˢ) : ℝˢ) ≤ ((min (j+1) g.n : ℕˢ) : ℝˢ) := by
    (suffices q0 : ∀ (j capture : ℕ), LE.le (α := ℝ) (Nat.cast (min j capture)) (Nat.cast (min (j + OfNat.ofNat (nat_lit 1)) capture)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (min j g.n)
        let q12 := min (j + 1) g.n
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q14 :); have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.n q4) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat j g.n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (min j g.n) _ (fun i => min (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (min j g.n)) _ (fun i => Nat.cast (min (q2 i) (q4 i)))
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ q4 q15 q5 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMinHy._proof_1 ℕ instMinNat (j + 1) g.n) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => min (q2 i + 1) (q4 i)) (@Transfer.Prog.models_empty q1) q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q12) _ (fun i => Nat.cast (min (q2 i + 1)
          (q4 i))) q11 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); clear j; intro j capture); exact_mod_cast (by omega : min j _ ≤ min (j+1) _)
  gcongr; exact g.nn

theorem error_range (p : g.Shift) : 0 ≤ (hval p : ℝˢ)*g.error ∧
    (hval p : ℝˢ)*g.error ≤ g.h := by
  have u : (hval p : ℝˢ) ≤ g.k := by (suffices q0 : ∀ (capture : ℕ) (p : Fin capture), LE.le (α := ℝ) (Nat.cast p.val) (Nat.cast capture) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.k q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                           (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin g.k) _ p _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.k p) _ q8 :);
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval p) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hnatCast._proof_1 ℝ Real.instNatCast (hval p)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval p)) _ (fun i => Nat.cast (q5 i).val)
                                           (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.k) _ q7 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ℝ) (fixed ℝ) _ (hnatCast g.k) _ (fun i => Nat.cast (q2 (q4.run i))) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun
                                           (q16 : ShelfModel.Sample) => q0 (q2 (q4.run q16)) (q5 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ (Shift g) _ _
                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                         exact Transfer.doneClose _ _ q23); clear p; intro capture p); exact_mod_cast p.isLt.le
  unfold error
  rw [← mul_div_assoc]
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have q3 := Tropic.Op.divRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast (hval p) * g.h) (hnatCast g.k)
     have q4 := Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast (hval p)) g.h (hnatCast (hval p) * g.h) rfl false false (trop_hnatCast (hval p)) (@nn G g)
     have q5 := Tropic.Step.inv_good ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast g.k)
       (Tropic.Op.inv { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast g.k)) rfl true false
     have q6 := Tropic.Step.prod_sign _ _ _ _ q3 false _ q4 (Iff.mpr q5 (trop_hnatCast g.k))
     have q7 := fun (q1 : ¬0 ≤ hnatCast (hval p) * g.h / hnatCast g.k) => q1 q6
     exact Classical.byContradiction q7)
  · rw [div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) (Tropic.fork q4 1 (fun h => hnatCast g.k) fun h => Tropic.Step.one q4) }) 1
                           (hnatCast g.k) 7 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) (Tropic.fork q4 1 (fun h => hnatCast g.k) fun h => Tropic.Step.one q4) }) 0
                           (Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k)) 7 rfl rfl
                         have q9 := Tropic.Op.leSub q4 (Tropic.Step.one q4) (hnatCast g.k)
                         have q10 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast g.k)) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) (hnatCast g.k))) q9 (@k_ge G g)
                         have q11 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q8 q10
                         have q15 := fun (q1 : @Not (@LT.lt (Hy ℝ) _ 0 (hnatCast g.k))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast g.k)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :);
                           have q7 := (Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q6 (Classical.byContradiction q5) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 7 0))) q11 :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                           (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q12 :);
                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                         exact Classical.byContradiction q15)),mul_comm g.h]
    exact mul_le_mul_of_nonneg_right u g.nn

def post (p : g.Shift) (Z : V.Flag) (j : ℕˢ) : V.Sub :=
  if j=0 then ⊤ else if j ≤ g.n then Z.cut (g.line p (j-1)) else ⊥

theorem legal_post :
    Legal (fun V : C.Obj => g.post (V:=V)) := by unfold post; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_ite (Plot.app (Plot.app (Plot.app
                                                   (legal_internal_eq J_3) (legal_auto (fixed ℕ) J_3)) a_3) (legal_auto 0 J_3)) (Plot.app (Sub.legal_top J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                   (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) a_3) (legal_auto g.n J_3))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_3) (Plot.app
      (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3)
      (plot_id J_3)))) (Plot.app (Plot.app (legal_line g J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) a_3)
      (legal_auto 1 J_3))))) (Plot.app (Sub.legal_bot J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))

theorem post_succ (p) (Z : V.Flag) (j) :
    g.post p Z (j+1) = if j < g.n then Z.cut (g.line p j) else ⊥ := by
  rw [post,if_neg (by (suffices q0 : ∀ (j : ℕ), ¬j + 1 = 0 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@instAddHy._proof_1 ℕ instAddNat j 1) _ q5 :); have q7 := (Transfer.tr_eq _ _ _ _ _ _ q6 (@Transfer.tr_std q1 ℕ 0) :); have q9 := (Transfer.finish _ _ (Transfer.tr_not _ _ q7) (fun (q8 : ShelfModel.Sample) => q0
                            (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                          exact Transfer.doneClose _ _ q12); clear j; intro j); simp)]
  simp only [show (j+1 ≤ g.n) ↔ (j < g.n) by (suffices q0 : ∀ (j capture : ℕ), j + 1 ≤ capture ↔ j < capture from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                                                   have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 i + 1)
                                                   (@Transfer.Prog.models_empty q1) q8 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 g.n q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ g.n _ q4 q9 q5 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ g.n _ q4 q6 q5 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :);
                                                   have q16 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q11 q13) q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                                 exact Transfer.doneClose _ _ q21); clear j; intro j capture); rfl,
    show j+1-1=j by (suffices q0 : ∀ (j : ℕ), j + 1 - 1 = j from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@instAddHy._proof_1 ℕ instAddNat j 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (j + 1) 1) _ q8 :);
                          have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q3) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                        exact Transfer.doneClose _ _ q14); clear j; intro j); omega]

def slices (p : g.Shift) (Z : V.Flag) : Slices V (g.n+1) where
  U := g.post p Z
  desc j := by
    rw [post_succ]
    split <;> try exact bot_le
    rename_i h
    rw [post,if_pos h.le]
    split <;> try exact le_top
    apply Z.antitone
    unfold line; gcongr
    · exact g.nn
    · (suffices q0 : ∀ (j : ℕ), LE.le (α := ℝ) (Nat.cast (j - OfNat.ofNat (nat_lit 1))) (Nat.cast j) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat j 1) _ q5 :);
            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j - 1) _ (fun i => q2 i - 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
            (j - 1)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (j - 1)) _ (fun i => Nat.cast (q2 i - 1)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast j) _ (fun i => Nat.cast (q2 i)) q9 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
          exact Transfer.doneClose _ _ q17); rename_i qc0; clear j h qc0; intro j); gcongr; omega
  start := by simp [post]
  stop := by simp [post_succ]
  leg := by exact fun I => Plot.app (Plot.app (Plot.app (legal_post g I) (legal_auto V I)) (legal_auto p I)) (legal_auto Z I)

theorem legal_slices :
    Legal (fun V : C.Obj => g.slices (V:=V)) := by unfold slices; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                     (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                        (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (legal_auto (g.n + 1) J_2) :) (Plot.app (Plot.app (Plot.app (legal_post g J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                        (plot_id J_2) :) :) :) a_2 :) :) (plot_proof fun i j => _) :) (plot_proof fun i => _) :) (plot_proof fun i => _) :) (plot_proof fun i => _) :)

abbrev part (p) (Z : V.Flag) (i : g.Row) := (g.slices p Z).slice i

theorem legal_part :
    Legal (fun V : C.Obj => g.part (V:=V)) := by unfold part; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                   (Slices.legal_slice J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                   (legal_auto (g.n + 1) J_3)) (Plot.app (Plot.app (Plot.app (legal_slices g J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                   (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                   (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3

abbrev trim (Z : V.Flag) := Z.clamp g.a g.b g.ma g.mb
theorem legal_trim :
    Legal (fun V : C.Obj => g.trim (V:=V)) := by unfold trim; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_clamp J_1) (Plot.app
                                                   (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1) (legal_auto g.a J_1)) (legal_auto (b g) J_1)) (plot_proof fun i => g.ma)) (plot_proof fun i => mb g)

theorem within (p) (Z : V.Flag) (i : g.Row) :
    (g.trim ((g.part p Z i).see Z)).Within (g.center (hval i) - g.h)
      (g.center (hval i) + g.h) := by
  have h : hval i ≤ g.n := by (suffices q0 : ∀ (capture : ℕ) (i : Fin (capture + 1)), i.val ≤ capture from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q5 := g.n + 1
                                  have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _
                                    (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :);
                                    have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
                                    have q21 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i) + 1)) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage)
                                    (@Rep.reidx q1 _ _ g.n q2 q3 q8)) (@Transfer.tr_std _ ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i) + 1)
                                    (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q5) _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@hval._proof_1 q5 i) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :);
                                    have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ (fun i => q2 (q8.run i)) q15 (Rep.reidx q3 q8) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
                                    have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q8.run q18)) (q9 q18) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (Row g) _ _ q7 q21 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                  exact Transfer.doneClose _ _ q24); clear i; intro capture i); exact Nat.le_of_lt_succ i.isLt
  have d := g.error_range p
  unfold trim center; rw [min_eq_left h]
  constructor
  · intro t e
    have u : t ≤ g.b := by
      apply le_trans e
      unfold b
      apply le_trans (sub_le_self _ g.nn)
      gcongr
      · exact g.nn
      · exact_mod_cast h
    rw [Flag.cut_clamp,if_neg u.not_gt]
    split; rfl
    rw [Sector.cut_see]
    apply top_unique
    rw [← Sector.up_le_up, Sector.up_down,Sector.up_top]
    apply le_trans _ le_sup_left
    refine le_inf ?_ le_rfl
    change g.post p Z (hval i) ≤ _
    rw [post,if_pos h]
    split
    · rename_i f; rw [f,hnatCast_zero] at e; (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              have q4 := Tropic.Op.scaleMul _ (Tropic.Step.zero q3) g.h (0 * g.h) _ _ rfl (Tropic.Op.zeroRow q3)
                                              let q5 := g.a + 0 * g.h - g.h
                                              let q6 := Tropic.Op.sub q3 t q5
                                              let q7 := Tropic.Op.sub q3 t g.a
                                              let q8 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 0 * g.h) fun h => g.h) (Tropic.fork q3 2 (fun h => g.a) fun h => g.a + 0 * g.h))
                                                                                (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q5) fun h => q6) (Tropic.fork q3 6 (fun h => t) fun h => q7)) }
                                              have q9 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q8 0 (0 * g.h) 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 g.h 17 rfl rfl) _ _ q4
                                              have q10 := Tropic.spot_intro q3 q8 3 (g.a + 0 * g.h) 17 rfl rfl
                                              have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 2 g.a 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 0 (0 * g.h) 17 rfl rfl) _ _ q10 rfl
                                              have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q11
                                              have q13 := Tropic.Lin.radd q3 q8 q6 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q3 q8 4 q5 17 rfl rfl) t
                                                (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q3 q8 6 t 17 rfl rfl) (Tropic.Op.subRow q3 t q5)
                                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 7 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 g.a 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 6 t 17 rfl rfl)
                                                (Tropic.Op.subRow q3 t g.a)
                                              have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                              have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q8 _ (@Tropic.Lin.radd q3 q8 q5 _ (@Tropic.spot_intro q3 q8 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 g.h 17 rfl rfl) _ _ q10
                                                (@Tropic.Op.subRow q3 _ _))) _ q15
                                              have q17 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q16)
                                              have q18 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q3 q8 1 g.h 17 rfl rfl) (@nn G g)
                                              have q19 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 t q5) e
                                              have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 5 q6 17 rfl rfl) q19
                                              have q21 := Tropic.Lin.plus q3 q8 true q7 (Tropic.Pack.spot (Nat.pow 17 1)) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q20
                                              have q24 := fun (q22 : Tropic.Good q3 true true q7) => Iff.mp (Iff.refl (¬t ≤ g.a)) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t _) q22)
                                              have q25 := Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q3 q8 _ 17 rfl rfl) q24
                                              exact Classical.byContradiction (fun (q1 : ¬⊤ ≤ Z.cut t) => q25))
    · rename_i f
      apply Z.antitone
      unfold line
      rw [show ((hval i - 1 : ℕˢ) : ℝˢ) = hval i - (1:ℝˢ) by
        (suffices q0 : ∀ (capture : Nat) (i : Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))), Not (@Eq Nat (@Fin.val (@HAdd.hAdd Nat Nat Nat
           (@instHAdd Nat instAddNat) capture (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i) (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))) → @Eq Real
           (@Nat.cast Real Real.instNatCast (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i)
           (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@Nat.cast Real Real.instNatCast (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) capture
           (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) from (by
            set_option backward.isDefEq.respectTransparency false in
            let q5 := g.n + 1
            have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (hval i - 1)
            have q29 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast (hval i)) 1
            have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.n q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _
              (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
              (fixed ℕ) _ q5 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q39 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2
              (q8.run i) + 1)) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
              (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ g.n q2 q3 q8)) (@Transfer.tr_std _ ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i) + 1)
              (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q5) _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 i) _ q13 :);
              have q15 := (Transfer.tr_eq _ _ (hval i) _ _ _ q14 (@Transfer.tr_std q8.stage ℕ 0) :); have q37 := (fun (q16 : Reidx q8.stage) (q17 : ∀ (i : ShelfModel.Sample), ¬(q9 (q16.run i)).val = 0) =>
              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.n _ (fun i => q2 (q8.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q8) q16) :); have q20 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q16.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat g.n 1) _ q20 :); have q22 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q8.run (q16.run i)) + 1) (@Transfer.Prog.models_empty q16.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q5) _ i _ (fun i => q9 (q16.run i)) q22
              (Rep.reidx q10 q16) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 i) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 (q16.run i)).val)
              (@Transfer.Prog.models_empty q16.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q16.stage ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
              (@instSubHy._proof_1 ℕ instSubNat (hval i) 1) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i - 1) _ (fun i => (q9 (q16.run i)).val - 1) (@Transfer.Prog.models_empty q16.stage) q27 :);
              have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q9
              (q16.run i)).val) (@Transfer.Prog.models_empty q16.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q16.stage ℝ 1) :); have q33 := (Transfer.tr_eq _ _
              (hnatCast (hval i - 1)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q28) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ (q17 q34) :); (Transfer.doneBase q16.stage _
              (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeProof _ _ _ f _ (Transfer.tr_not _ _ q15) q37 :) :); (Transfer.discharge _ _ (Row g) _ _ q7 q39 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
            exact Transfer.doneClose _ _ q42); clear i h e f; intro capture i f); rw [Nat.cast_sub (by omega),Nat.cast_one]]
      linarith only [e,d.1]
  · intro t e
    have u : g.a < t := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Op.sub q3 t g.a
                            let q5 := hnatCast (hval i) * g.h
                            let q6 := Tropic.Op.sub q3 t (g.a + q5 + g.h)
                            let q7 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => g.a) (Tropic.fork q3 2 (fun h => t) fun h => q5)) (Tropic.fork q3 5 (Tropic.fork q3 4
                              (fun h => g.a + q5) fun h => g.h) (Tropic.fork q3 6 (fun h => g.a + q5 + g.h) fun h => q6)) }
                            have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 g.a 17 rfl rfl) _ _ (Tropic.spot_intro q3 q7 2 t 17 rfl rfl) (Tropic.Op.subRow q3 t g.a)
                            have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q7 _ _ (Tropic.spot_intro q3 q7 1 g.a 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 3 q5 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 4 _ 17 rfl rfl) rfl)
                            have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 4 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 5 _ 17 rfl rfl) _ _
                              (@Tropic.spot_intro q3 q7 6 _ 17 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 7 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 6 _ 17 rfl rfl) t _
                              (Tropic.spot_intro q3 q7 2 t 17 rfl rfl) (@Tropic.Op.subRow q3 t _)))
                            have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9) _ q10
                            have q17 := Tropic.Lin.ofGood q3 q7 true q6 false g.h (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q3 q7 5 g.h 17 rfl rfl) (@nn G g)
                            have q18 := Tropic.Step.prod_sign q3 (hnatCast (hval i)) g.h q5 rfl false false (trop_hnatCast (hval i)) (@nn G g)
                            have q19 := Tropic.Lin.ofGood q3 q7 true q6 false q5 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q3 q7 3 q5 17 rfl rfl) q18
                            have q20 := Tropic.Lin.plus q3 q7 true q6 (Tropic.Pack.spot (Nat.pow 17 5)) q17 (Tropic.Pack.spot (Nat.pow 17 3)) q19
                            have q23 := fun (q21 : Tropic.Good q3 true true q6) => Iff.mp (@Tropic.Op.ltNot q3 _ t) e (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t _) q21)
                            have q25 := fun (q1 : ¬g.a < t) => have q13 := (fun (q12 : ¬Tropic.Op.le q3 t g.a) => q1 (Iff.mpr (Tropic.Op.ltNot q3 g.a t) q12) :); have q14 := (@Iff.mp _ (Tropic.Good q3 true true q4)
                              (Tropic.Op.leSub q3 t g.a) (Classical.byContradiction q13) :); have q15 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q7 0 q4 17 rfl rfl) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q6 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q15 :);
                              (Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 (@Tropic.checked q3 q7 _ 17 rfl rfl) q23 :)
                            exact Classical.byContradiction q25)
    rw [Flag.cut_clamp,if_neg u.not_ge]
    split; rfl
    rename_i f
    have l : hval i < g.n := by
      rcases h.lt_or_eq with l|l; exact l
      rw [l] at e; unfold b at f; (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := g.a + hnatCast g.n * g.h
                                   let q5 := q4 + g.h
                                   let q6 := Tropic.Op.sub q3 t q5
                                   let q7 := Tropic.Op.sub q3 t q4
                                   let q8 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => g.h) fun h => q5)) (Tropic.fork q3 3 (fun h => q6) (Tropic.fork q3 4
                                     (fun h => t) fun h => q7)) }
                                   have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) (Tropic.Op.subRow q3 t q5)
                                   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 4 t 13 rfl rfl) (Tropic.Op.subRow q3 t q4)
                                   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                     (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) rfl)) _ q11
                                   have q13 := Tropic.Lin.ofGood q3 q8 true q6 false g.h (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q3 q8 1 g.h 13 rfl rfl) (@nn G g)
                                   have q16 := fun (q14 : ¬Tropic.Op.le q3 t q4) => Iff.mp (@Iff.refl _) f (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 q4 t) q14)
                                   have q17 := @Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 t q4) (Classical.byContradiction q16)
                                   have q18 := Tropic.Lin.ofGood q3 q8 true q6 true q7 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q3 q8 5 q7 13 rfl rfl) q17
                                   have q19 := Tropic.Lin.plus q3 q8 true q6 (Tropic.Pack.spot (Nat.pow 13 1)) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q18
                                   have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q12) _ q19
                                   have q23 := fun (q21 : Tropic.Good q3 true true q6) => Iff.mp (Tropic.Op.ltNot q3 q5 t) e (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t q5) q21)
                                   have q24 := Tropic.Lin.finish q3 q8 true q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 13 5))))) q20 0 (@Tropic.checked q3 q8 _ 13 rfl rfl) q23
                                   exact Classical.byContradiction (fun (q1 : ¬hval i < g.n) => q24))
    rw [Sector.cut_see]
    apply bot_unique
    rw [← Sector.up_le_up, Sector.up_down,Sector.up_bot]
    refine sup_le (inf_le_left.trans ?_) le_rfl
    change _ ≤ g.post p Z (hval i + 1)
    rw [post_succ,if_pos l]
    apply Z.antitone
    unfold line; linarith only [e,d.2]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
