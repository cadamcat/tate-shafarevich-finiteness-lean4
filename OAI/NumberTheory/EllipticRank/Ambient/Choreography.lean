-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Premises
public import OAI.NumberTheory.EllipticRank.Ambient.Production

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

def runbits := Ejbits 30 - 1

theorem runbits_succ : runbits + 1 = Ejbits 30 := by
  have : 1 ≤ Ejbits 30 := by exact_mod_cast (show (1:ℝˢ) ≤ Ejbits 30 by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Hy ℝ) := hnatCast (Ejbits 30)
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                         let q5 := Tropic.Step.one q4
                                                                         let q6 := hlog (Q 510000000)
                                                                         have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                              q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 0 (Tropic.Op.sub q4 q5 q2) 15 rfl rfl
                                                                         have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                              q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 1 q2 15 rfl rfl
                                                                         have q9 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                              q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 2 q5 15 rfl rfl
                                                                         have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 q5 q2)
                                                                         have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) q2 _ q8 _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl)
                                                                           (@Tropic.Op.subRow q4 _ q2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) q6 _
                                                                           (@Tropic.spot_intro q4 _ 6 q6 15 rfl rfl) (@Tropic.Op.subRow q4 q6 _))
                                                                         have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                                                         have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@logQ_large _)))
                                                                         have q14 := Tropic.Lin.plus q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h => q5))
                                                                                                             (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) true q6 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 6)))))) (Tropic.Lin.ofZero _ _ true q6 _ q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q13)
                                                                         have q19 := Tropic.Op.leSub q4 (hnatCast (Qbits 510000000)) q2
                                                                         have q20 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2)) q19 (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                                         have q21 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                               q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 3 (Tropic.Op.sub q4 (hnatCast
                                                                           (Qbits 510000000)) q2) 15 rfl rfl
                                                                         have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                                                                               q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast
                                                                           (Qbits 510000000)) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) 5 (Tropic.Op.sub q4 q6 (hnatCast
                                                                           (Qbits 510000000))) 15 rfl rfl
                                                                         have q23 := Tropic.Op.leSub q4 q6 (hnatCast (Qbits 510000000))
                                                                         have q24 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000)))) q23 (@And.left _ _ (@Qbits_cmp _))
                                                                         have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q21 q20) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q24)
                                                                         have q28 := fun (q1 : ¬1 ≤ q2) => have q17 := (fun (q15 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q5 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 q2)
                                                                           (@Tropic.Step.sign_cover q4 _ q15)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 (Classical.byContradiction q17) :); have q26 := (Tropic.Lin.plus _ _ _ _
                                                                           (Tropic.Pack.spot (Nat.pow 15 0)) q18 _ q25 :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2)
                                                                                                                                                      (Tropic.fork q4 1 (fun h => q2) fun h => q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                                                                                              (fun h => Tropic.Op.sub q4 (hnatCast (Qbits 510000000)) q2) fun h => hnatCast (Qbits 510000000)) (Tropic.fork q4 5
                                                                                                                              (fun h => Tropic.Op.sub q4 q6 (hnatCast (Qbits 510000000))) fun h => q6)) }) true q6 true (Tropic.Pack.spot
                                                                                                                              (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                                                                                              (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                                                                              (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))
                                                                                                                              (Tropic.Lin.plus _ _ _ _ _ q14 _ q26) 0 (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _
                                                                           (@Tropic.Op.ltNot q4 _ q6) (@And.left _ _ (@logQ_large _))) :)
                                                                         exact Classical.byContradiction q28))
  unfold runbits; (suffices q0 : ∀ (capture : ℕ), (@LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) capture) → @Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ
                     (nat_lit 1) One.toOfNat1)) capture from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q4 := Ejbits 30
                      have q19 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 1) :); have q17 := (fun
                        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :);
                        have q16 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 1 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q4 1) _
                        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q8)) (@Transfer.tr_std _ ℕ _)) :);
                        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 - 1) _ (fun i => q2 (q8.run i) - 1) (@Transfer.Prog.models_empty q8.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q8.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (q4 - 1) 1) _ q12 :); have q15 := (Transfer.finish _ _
                        (Transfer.tr_eq _ _ _ _ _ _ q13 (Rep.reidx q3 q8)) (fun (q14 : ShelfModel.Sample) => q0 _ (q9 q14)) :); (Transfer.doneBase q8.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ this _ q7 q16 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                      exact Transfer.doneClose _ _ q19); clear this; intro capture this)
  exact Nat.sub_add_cancel this

variable [Spectrum.WAPI]

/-- Finite menu design. -/
def Choreography (P : Hy Program → Prop) : Prop :=
  ∀ s : Hy Scenery, Premises s →
    ∃ q : Hy Program, (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => Scenery) (fun ρ => (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq2
                             (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ qq4 (@Transfer.tr_std qq1 (Type 2) Scenery) :);
                             (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                           exact Transfer.doneClose _ _ qq8))) = s ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed ℕ) (by
                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                          have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Program) (fixed Program) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _
                                                                            (fixed ℕ) _ qq4 (@Transfer.tr_std qq1 Type ℕ) :); (Transfer.doneBase qq1 _ qq5 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                                                                          exact Transfer.doneClose _ _ qq8))) = runbits ∧ P q

end OAI.NumberTheory.EllipticRank.Casting
