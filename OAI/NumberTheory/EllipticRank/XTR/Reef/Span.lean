-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Beam
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Overlap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Pier

/-- Quiet pairs on a centered cube with parity recoding.
To contradict loudness by reading binary forms. -/
structure Silent (p : Pier A) (f : Menu A) (X : Board A V) (m : G.R) : Prop where
  surf : Surf wave f X m
  smooth : Smooth wave X m
  ground : Ground X
  gate : braid p ∈ f
  q12 : Quiet m (X {fst p}) (X {snd p})
  q21 : Quiet m (X {snd p}) (X {fst p})
  q3 : Quiet m (X {thd p}) (X (pair p))

namespace Silent
variable {p : Pier A} (h : Silent p f X m)
include h

theorem lx : Legal X := h.surf.legal

def traceCut (S : HFinset A) (q : HPerm (Sea A)) (t : ℝˢ) : Pool V (Sea A) m :=
  mark m (fun x => X S (q x)) t (by have l : Legal X := h.lx; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto S J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q) J) ‹Plot x›)))

theorem anti (S q) : Antitone (h.traceCut S q) := fun _ _ => mark_antitone

theorem light (x) : (X ∅ x).Within (-strip) strip :=
  (h.ground x).mono (by unfold strip; (set_option backward.isDefEq.respectTransparency false in
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 := Tropic.Step.one q4
                                       have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                       let q8 := Tropic.Step.two q4
                                       let q9 := Q 509999970
                                       have q10 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 0 q5 16003 rfl rfl
                                       have q11 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q10)
                                       have q13 := Tropic.Step.inv_good q4 q9 (Tropic.Op.inv q4 q9) rfl true true
                                       have q16 := fun (q12 : Tropic.Good q4 false false q9) => have q14 := (Iff.mpr (@Tropic.Step.inv_good q4 q9 _ rfl _ _) q12 :);
                                         (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _)) (Iff.mp q13 (Tropic.Step.of_zero _ _ true q14)) :)
                                       have q17 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 1 q9 16003 rfl rfl
                                       have q18 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 2 (Tropic.Op.inv q4 q9) 16003 rfl rfl
                                       have q19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q4 q9)
                                       have q20 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 q19 q16)
                                       have q22 := Tropic.Op.scaleMul _ _ _ (1 / 1000) _ _ (Tropic.Op.divRow q4 q5 1000) (Tropic.Op.oneRow q4)
                                       have q23 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 4 (1 / 1000) 16003 rfl rfl
                                       have q24 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 3 (Tropic.Op.inv q4 1000) 16003 rfl rfl
                                       have q25 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q24 _ _ q22) 1000
                                       have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 16003 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 _ 6 _ 16003 rfl rfl)
                                         (@Tropic.Op.negRow q4 _))) 1000
                                       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 16003 rfl rfl) q5 _ q10 1000 1 (@Tropic.Op.scaleInv q4 _ 0 999 (@Tropic.Op.castRow q4 1000))) _
                                         (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                       have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 16003 rfl rfl) _ _ q18 1 1 (@Tropic.Op.scaleMul q4 q5 _ _ 1 1 (@Tropic.Op.divRow q4 q5 q9)
                                         (Tropic.Op.oneRow q4)))
                                       have q29 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 9 (Tropic.Op.sub q4 (-(1 / 1000)) (-grain)) 16003 rfl rfl
                                       have q30 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 8 (-grain) 16003 rfl rfl
                                       have q31 := Tropic.spot_intro q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9)
                                                                             (Tropic.fork q4 3 (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4)
                                         (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) 5 (-(1 / 1000)) 16003 rfl rfl
                                       have q32 := Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 (Tropic.Op.subRow q4 (-(1 / 1000)) (-grain))
                                       have q33 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) 1000
                                       have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 16003 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 16003 rfl rfl) _ _
                                         (@Tropic.spot_intro q4 _ 6 _ 16003 rfl rfl) (@Tropic.Op.negRow q4 _)) 1000) _ q33
                                       have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q28 1000) _ q34
                                       have q36 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q35)
                                       have q49 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                       have q50 := Tropic.checked q4 ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9) (Tropic.fork q4 3
                                                                          (fun h => Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4) (Tropic.fork q4 7
                                         (fun h => 1 / q9) (Tropic.fork q4 8 (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16003 1)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 16003 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 16003 1)) (Tropic.Pack.spot (Nat.pow 16003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16003 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16003 0))))))) 16003 rfl rfl
                                       have q52 := fun (q1 : ¬-(1 / 1000) ≤ -grain) => have q39 := (fun (q37 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (-(1 / 1000)) (-grain))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                         (@Tropic.Step.sign_cover q4 _ q37)) :); have q40 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q29 (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                         (Nat.pow 16003 9)) q40 1000 :); have q45 := (fun (q21 : ¬Tropic.Cmp q4 q8 q5 (Tropic.Op.inv q4 q9)) => have q42 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16003 2)))
                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q21) 1000 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q36 _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q41) :); (Tropic.Lin.finish q4
                                         ({ base := 16003, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.inv q4 q9) (Tropic.fork q4 3 (fun h =>
                                              Tropic.Op.inv q4 1000) fun h => 1 / 1000))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => -(1 / 1000)) fun h => Tropic.Step.zero q4) (Tropic.fork q4 7 (fun h => 1 / q9) (Tropic.fork q4 8
                                         (fun h => -grain) fun h => Tropic.Op.sub q4 (-(1 / 1000)) (-grain)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 16003 0)) q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 3)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 3)) 1))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16003 5)) (Tropic.Pack.spot (Nat.pow 16003 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16003 6))))) 1000))) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 2)) 1)))) 1000) (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16003 8)) (Tropic.Pack.spot (Nat.pow 16003 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16003 6)))) 1000)
                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16003 9)) (Tropic.Pack.spot (Nat.pow 16003 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 16003 5))))) 1000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16003 2))) 1000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16003 9)) 1000))) q43 0
                                         (@Tropic.checked q4 _ _ 16003 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q18 (Classical.byContradiction q45) q7 (Tropic.Mag.rootMark q4 q8) :);
                                         have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q20) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ q47 :);
                                         have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q17 q49 q7 _ q48 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                       exact Classical.byContradiction q52)) (by unfold strip; (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                let q5 := Tropic.Step.one q4
                                                                                                have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                let q8 := Tropic.Step.two q4
                                                                                                let q9 := Q 509999970
                                                                                                have q10 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 0 q5 10003 rfl rfl
                                                                                                have q11 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                                                have q13 := Tropic.Step.inv_good q4 q9 (Tropic.Op.inv q4 q9) rfl true true
                                                                                                have q16 := fun (q12 : Tropic.Good q4 false false q9) => have q14 := (Iff.mpr (@Tropic.Step.inv_good q4 q9 _ rfl _ _) q12 :);
                                                                                                  (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q9) (@And.left _ _ (@Q_large _)) (Iff.mp q13
                                                                                                  (Tropic.Step.of_zero _ _ true q14)) :)
                                                                                                have q17 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 1 q9 10003 rfl rfl
                                                                                                have q18 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 2
                                                                                                  (Tropic.Op.inv q4 q9) 10003 rfl rfl
                                                                                                have q19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q4 q9)
                                                                                                have q20 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 q19 q16)
                                                                                                have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 10003 rfl rfl) _ _ q18 1 1
                                                                                                  (@Tropic.Op.scaleMul q4 q5 _ _ 1 1 (@Tropic.Op.divRow q4 q5 q9) (@Tropic.Op.oneRow q4)))
                                                                                                have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q22 1000) _ (@Tropic.Lin.rscale q4 _ _ _
                                                                                                  (@Tropic.spot_intro q4 _ 4 _ 10003 rfl rfl) q5 _ q10 1000 1 (@Tropic.Op.scaleInv q4 _ 0 999 (@Tropic.Op.castRow q4 1000)))
                                                                                                have q24 := Tropic.Op.scaleMul _ _ _ (1 / 1000) _ _ (Tropic.Op.divRow q4 q5 1000) (Tropic.Op.oneRow q4)
                                                                                                have q25 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 5 (1 / 1000) 10003 rfl rfl
                                                                                                have q26 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 4
                                                                                                  (Tropic.Op.inv q4 1000) 10003 rfl rfl
                                                                                                have q27 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q25 _ _ q26 _ _ q24) 1000
                                                                                                have q28 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _
                                                                                                  (@Tropic.spot_intro q4 _ 6 _ 10003 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro q4 _ 3 _ 10003 rfl rfl) (@Tropic.Op.subRow q4 _ _))) 1000
                                                                                                have q29 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                                                                                have q33 := Tropic.spot_intro q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9)
                                                                                                                                      fun h => Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h =>
                                                                                                  Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) 6 (Tropic.Op.sub q4 (1 / q9)
                                                                                                  (1 / 1000)) 10003 rfl rfl
                                                                                                have q43 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                have q44 := Tropic.checked q4 ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h =>
                                                                                                                                   Tropic.Op.inv q4 q9)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h => Tropic.Op.inv q4 1000)
                                                                                                  (Tropic.fork q4 5 (fun h => 1 / 1000) fun h => Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10003 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10003 1)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10003 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 0))))))) 10003 rfl rfl
                                                                                                have q46 := fun (q1 : ¬grain ≤ 1 / 1000) => have q32 := (fun (q30 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (1 / q9) (1 / 1000))) => q1
                                                                                                  (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q30)) :); have q34 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q33
                                                                                                  (Classical.byContradiction q32) :); have q35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 10003 6)) q34 1000 :); have q39 := (fun
                                                                                                  (q21 : ¬Tropic.Cmp q4 q8 q5 (Tropic.Op.inv q4 q9)) => have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q21) 1000 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                  (Tropic.Lin.ofZero _ _ true q5 _ q29) _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q35) :); (Tropic.Lin.finish q4
                                                                                                  ({ base := 10003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q9) fun h => Tropic.Op.inv q4 q9))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => 1 / q9) fun h => Tropic.Op.inv q4 1000) (Tropic.fork q4 5 (fun h => 1 / 1000) fun h =>
                                                                                                  Tropic.Op.sub q4 (1 / q9) (1 / 1000))) }) true q5 true (Tropic.Pack.spot (Nat.pow 10003 0)) q10 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10003 3)) 1)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10003 2)) 1)))) 1000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 4)) 1000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10003 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10003 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                  (Nat.pow 10003 4)) 1))) 1000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10003 6))
                                                                                                  (Tropic.Pack.spot (Nat.pow 10003 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10003 3))))) 1000))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10003 2))) 1000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10003 6)) 1000))) q37 0
                                                                                                  (@Tropic.checked q4 _ _ 10003 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q18
                                                                                                  (Classical.byContradiction q39) q7 (Tropic.Mag.rootMark q4 q8) :); have q41 := (Tropic.Mag.plus _ _ _ _
                                                                                                  (Tropic.Mag.ofUnit _ _ q8 _ q20) _ q40 :); have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ q41 :);
                                                                                                  have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q17 q43 q7 _ q42 q44 :); (Tropic.Mag.finish _ _ q45 :)
                                                                                                exact Classical.byContradiction q46))

omit h in
theorem addGap (a b c d : V.Flag) : e (a+c) (b+d) ≤ a.quadGap b c d := by
  have k := a.d_mid_quad b c d
  simp only [Flag.mid,Flag.d_def,Flag.finePt_scale,Arena.Pt.d_smul] at k
  unfold e; rw [Flag.d_def]
  rw [show max (G.res (1/2)) 0 = 1/2 from by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 := max (Scale.res G (1 / 2)) 0
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                              let q8 := Tropic.Op.inv q6 4
                                              let q9 := Scale.R.val (Scale.res G (1 / 2))
                                              let q10 := 1 / 2 - q9
                                              let q11 := Tropic.Step.one q6
                                              let q12 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                                              let q13 := @max (NSA.Obj.El (fixed ℝ)) _ q9 (@Scale.R.val G 0)
                                              let q14 := Tropic.Op.sub q6 q13 q9
                                              let q15 := Tropic.Step.zero q6
                                              let q16 := Tropic.Op.sub q6 q13 q12
                                              let q17 : (Tropic.Basis q6) := { base := 43, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q12) (Tropic.fork q6 3 (fun h =>
                                                                                 q14) fun h => q9))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q13) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q13 q15) fun h => q15)) (Tropic.fork q6 8
                                                (fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 9 (fun h => q8) fun h => q16))) }
                                              have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q14 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q13 43 rfl rfl)
                                                (Tropic.Op.subRow q6 q13 q9)
                                              have q19 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) 2
                                              have q20 := Tropic.spot_intro q6 q17 8 (Tropic.Op.inv q6 2) 43 rfl rfl
                                              have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                              have q22 := Tropic.Lin.rscale _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) _ _ q21
                                              have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 43 rfl rfl) q15 _ (@Tropic.spot_intro q6 q17 7 q15 43 rfl rfl) q13 _
                                                (Tropic.spot_intro q6 q17 5 q13 43 rfl rfl) (@Tropic.Op.subRow q6 q13 q15)) 2) _ q22
                                              have q24 := Tropic.Op.scaleMul _ _ _ q12 _ _ (Tropic.Op.divRow q6 q11 2) (Tropic.Op.oneRow q6)
                                              have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) _ _ q20 _ _ q24
                                              have q26 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 4)
                                              have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 9 q8 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) _ _ q26
                                              have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 q10 _ (@Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q9 _
                                                (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) (@Tropic.Op.subRow q6 q12 q9)) 2)
                                              have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 2) _ q28
                                              have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23) _ q29
                                              have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q15)
                                              have q32 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 7 q15 43 rfl rfl) q31
                                              have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) q32 2
                                              have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q30) _ q33
                                              have q35 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q17 3 q14 43 rfl rfl) (Tropic.Op.maxX q6 q9 q15)
                                              have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q35 2
                                              let q38 := Tropic.Step.two q6
                                              have q41 := fun (q39 : Tropic.Good q6 false false q8) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.of_zero _ _ true q39)
                                              have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 10 q16 43 rfl rfl) q12 _
                                                (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 5 q13 43 rfl rfl) (@Tropic.Op.subRow q6 q13 q12))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q10 _
                                                (@Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) (@Tropic.Op.subRow q6 q12 q9)))
                                              have q44 := Tropic.Lin.ofZero _ _ false q16 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q43)
                                              let q52 := Scale.R.val q3
                                              have q57 := Iff.refl (¬Grow (Scale.v G) 1 (1 / 2 - Scale.R.val (Scale.res G (1 / 2))))
                                              have q58 := Tropic.Op.impApp _ _ (@Scale.res_approx G (1 / 2)) (@Scale.R.mod G (1 / 2))
                                              have q59 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q10) q57 q58
                                              have q62 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 10)))))) 43 rfl rfl
                                              have q81 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q6 q17 _ (Tropic.Lin.rzNeg _ _ _ q18) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 43 rfl rfl) q15 _
                                                (Tropic.spot_intro q6 q17 7 q15 43 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 5 q13 43 rfl rfl) (@Tropic.Op.subRow q6 q13 q15)))
                                              have q82 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q17 7 q15 43 rfl rfl) q31
                                              have q83 := Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) q82
                                              have q85 := Tropic.spot_intro q6 q17 6 (Tropic.Op.sub q6 q13 q15) 43 rfl rfl
                                              have q101 := Tropic.Op.scalePos q6 q12 1 0 (Tropic.Op.chain _ q12 _ 1 1 _ _ q24 q21)
                                              have q106 := fun (q104 : Tropic.Good q6 false false q12) => Tropic.Op.scalePos q6 q12 1 0 (Tropic.Op.chain _ q12 _ 1 1 _ _ q24 q21) (Tropic.Step.of_zero q6 q12 true q104)
                                              have q112 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.swap
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 43 8)) 1))) 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 1))) 1))) 43 rfl rfl
                                              have q114 := fun (q108 : ¬Tropic.Cmp q6 q38 q11 q12) => have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) q108 :);
                                                have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q109 2 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q11 _
                                                (@Tropic.Lin.rzPlus q6 q17 _ q22 _ (Tropic.Lin.rzTimes _ _ _ q25 2))) _ q110 :);
                                                (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                   (Nat.pow 43 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 1))) 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) 2)) q111 0 q112
                                                   (Tropic.Step.pos_one q6) :)
                                              have q115 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) (Classical.byContradiction q114)
                                                (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q6 (Scale.v G))
                                              have q116 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 1)))))) 43 rfl rfl
                                              have q118 := fun (q1 : ¬q3 = 1 / 2) => have q49 := (fun (q47 : Tropic.Good q6 false false q16) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q13 q12) q47)) :);
                                                have q53 := (fun (q51 : @Eq (NSA.Obj.El (fixed ℝ)) q52 (@Scale.R.val G (1 / 2))) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 _) q51) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (1 / 2))
                                                (Iff.mpr (@Iff.refl _) q53) :); have q56 := (fun (q50 : ¬Tropic.Cmp q6 (Scale.v G) q11 q16) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub (NSA.Obj.El
                                                (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q52 (@Scale.R.val G (1 / 2)))))) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 10 q16 43 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.rootMark q6
                                                (Scale.v G)) :); have q64 := (fun (q46 : Tropic.Cmp q6 q38 q16 q10) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 10 q16 43 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q46 q49 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) q59 (Tropic.Step.cmp_link _ _ _ _ q46 q49) _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :) :);
                                                have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q64 :); have q68 := (fun (q42 : Tropic.Good q6 false false q14) =>
                                                have q45 := (Tropic.Lin.ofGood _ _ false q16 true _ _ (Tropic.spot_intro q6 q17 3 q14 43 rfl rfl) q42 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 3))) q45 (Tropic.Pack.spot (Nat.pow 43 0)) q65 :); (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q6 q17 10 q16 43 rfl rfl)
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 43 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q66) 0
                                                (@Tropic.checked q6 q17 _ 43 rfl rfl) q49 :) :); have q70 := (fun (q37 : Tropic.Cmp q6 q38 q8 (Tropic.Op.sub q6 q13 q15)) => Tropic.Step.cmp_link _ _ _ _ q37 q41
                                                (Tropic.Op.maxComp q6 q9 q15 q68) :); have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q17 6 _ 43 rfl rfl) q70 :); have q72 := (Tropic.Lin.times _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) q71 2 :); have q77 := (fun (q4 : ¬Tropic.Promo q6 true q8 q10) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q4 :); have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q73 2 :);
                                                have q75 := (Tropic.Lin.plus _ _ _ _ _ q36 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q74) :); (Tropic.Lin.finish q6 q17 true q8 true (Tropic.Pack.spot (Nat.pow 43 9))
                                                (@Tropic.spot_intro q6 _ 9 q8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 43 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 43 9)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) 2))
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) 2) (Tropic.Pack.times
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q75) 3 (@Tropic.checked q6 q17 _ 43 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q26) :) :);
                                                have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q86 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q13 q15) true (Tropic.Op.maxComp q6 q9 q15 q68) :);
                                                have q93 := (fun (q88 : Tropic.Good q6 true true q14) => have q89 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q6 q9 q15) q88 :); have q90 := (Tropic.Lin.ofGood _ _ false q16 true _ _
                                                (Tropic.spot_intro q6 q17 3 q14 43 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q90 (Tropic.Pack.spot (Nat.pow 43 0)) q65 :);
                                                (Tropic.Lin.finish q6 q17 false q16 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q6 q17 10 q16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q91) 0 (@Tropic.checked q6 q17 _ 43 rfl rfl) q49 :) :); have q95 := (fun
                                                (q80 : ¬Tropic.Promo q6 false q14 q9) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl) q80 :); have q87 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.spot (Nat.pow 43 4)) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q85 q86) :); (Tropic.Lin.finish q6 q17 true q14 true
                                                (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q6 q17 3 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q87) 0 (@Tropic.checked q6 q17 _ 43 rfl rfl) q93 :) :);
                                                have q96 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95) :); have q97 := (Tropic.Lin.ofGood _ _ true q12 true _ _ (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl)
                                                (Tropic.Step.sign_cover _ _ q96) :); have q103 := (fun (q79 : ¬Tropic.Cmp q6 q38 q12 q10) => have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q79 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) q97 (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 43 0))) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q12 _ (@Tropic.Lin.radd q6 q17 q10 _ (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) q9 _
                                                (Tropic.spot_intro q6 q17 4 q9 43 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) (@Tropic.Op.subRow q6 q12 q9))) _ q99 :); (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot
                                                (Nat.pow 43 2)) (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 4)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))) q100 0
                                                (@Tropic.checked q6 q17 _ 43 rfl rfl) q101 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q12 43 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl)
                                                (Classical.byContradiction q103) q106 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q10 43 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q17 1 q11 43 rfl rfl) q59 (Tropic.Step.cmp_link _ q38 _ _ q78 q41) _ (Tropic.Mag.plus _ _ _ _ q107 _ q115) q116 :); (Tropic.Mag.finish _ _ q117 :)
                                              exact Classical.byContradiction q118)] at k
  linarith only [k]

theorem link (a c) (r : Rect a (pair p) c ∅) (q : HPerm (Sea A)) :
    Small pebble m
      (d2 (fun x => X a (q x)+X c (q x)) (fun x => X (pair p) (q x)+X ∅ (q x))) := by
  have l : Legal X := h.lx
  rw [compose (lx := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (l J) (legal_auto c J)) ‹Plot x›))
    (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto (pair p) J)) ‹Plot x›)) (Plot.app (Plot.app (l J) (legal_auto ∅ J)) ‹Plot x›))
    (fun x => X a x + X c x) (fun x => X (pair p) x + X ∅ x) q]
  have k : d2 (fun x => X a x+X c x) (fun x => X (pair p) x+X ∅ x) ≤
      gap (X a) (X (pair p)) (X c) (X ∅) := by
    unfold gap d2; (suffices qqq0 : ∀ (i : NSA.Obj.El (Sea A)), e ((fun x => X a x + X c x) i) ((fun x => X (pair p) x + X ∅ x) i) ≤ e (X a i) (X (pair p) i) + e (X (pair p) i) (X c i) + e (X c i) (X ∅ i) + e (X ∅ i) (X a i) - e (X a i)
                      (X c i) - e (X (pair p) i) (X ∅ i) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qqi1
                       let qq4 : (Space.{1}) := internalSpace Dyn
                       let qq12 : (NSA.Obj.El (HFinset A)) := ∅
                       have qq16 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El (Sea A)) (qq3 : Plot qq2) => have qq5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq1 :); have qq6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) a qq1 :); have qq7 := (Plot.app (Plot.app (@Flag.legal_add G κ C qq1) qq5) (Plot.app (Plot.app (l qq1) qq6) qq3) :); have qq8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c qq1 :);
                         have qq9 := (Plot.app qq7 (Plot.app (Plot.app (l qq1) qq8) qq3) :); have qq10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) (pair p) qq1 :); have qq11 := (Plot.app (Plot.app (@Flag.legal_add G κ C qq1) qq5)
                         (Plot.app (Plot.app (l qq1) qq10) qq3) :); have qq13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) qq12 qq1 :); have qq14 := (Plot.app qq11 (Plot.app (Plot.app (l qq1) qq13) qq3) :);
                         (Plot.app (Plot.app (Plot.app (@legal_e G κ C qq1) qq5) qq9) qq14 :)
                       let qq17 := Space.witness qq4
                       have qq18 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X a i + X c i) (X
                         (pair p) i + X qq12 i)) qq16
                       have qq19 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                       have qq20 := @Scale.instSmallProdObj _ _ _ qq19 instSmallRootSheet
                       have qq21 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                       have qq22 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq21)
                       have qq23 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq20 qq22)
                       have qq24 := @instHFiniteOfTestable _ qq23
                       have qq25 := @tape_nonempty A Reed
                       let qq26 := HDist.measure (HDist.unif (Sea A))
                       have qq27 := @HMeasure.slim_of_testable _ qq26 qq23
                       have qq28 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                       have qq29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X a i + X c i) (X (pair p) i + X qq12 i)) qq18
                       have qq38 := fun (qq30 : Probe) (qq31 : NSA.Obj.El qq30.obj → NSA.Obj.El (Sea A)) (qq32 : Plot qq31) => have qq33 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq30 :); have qq34 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) a qq30 :); have qq35 := (Plot.app (Plot.app (@legal_e G κ C qq30) qq33) (Plot.app (Plot.app (l qq30) qq34) qq32) :); have qq36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A))
                         (pair p) qq30 :); (Plot.app qq35 (Plot.app (Plot.app (l qq30) qq36) qq32) :)
                       have qq39 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X a i) (X (pair p) i)) qq38
                       have qq40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X a i) (X (pair p) i)) qq39
                       have qq49 := fun (qq41 : Probe) (qq42 : NSA.Obj.El qq41.obj → NSA.Obj.El (Sea A)) (qq43 : Plot qq42) => have qq44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq41 :); have qq45 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) (pair p) qq41 :); have qq46 := (Plot.app (Plot.app (@legal_e G κ C qq41) qq44) (Plot.app (Plot.app (l qq41) qq45) qq43) :); have qq47 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) c qq41 :); (Plot.app qq46 (Plot.app (Plot.app (l qq41) qq47) qq43) :)
                       have qq50 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (pair p) i) (X c i)) qq49
                       have qq51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X (pair p) i) (X c i)) qq50
                       have qq60 := fun (qq52 : Probe) (qq53 : NSA.Obj.El qq52.obj → NSA.Obj.El (Sea A)) (qq54 : Plot qq53) => have qq55 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq52 :); have qq56 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) c qq52 :); have qq57 := (Plot.app (Plot.app (@legal_e G κ C qq52) qq55) (Plot.app (Plot.app (l qq52) qq56) qq54) :); have qq58 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) qq12 qq52 :); (Plot.app qq57 (Plot.app (Plot.app (l qq52) qq58) qq54) :)
                       have qq61 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X c i) (X qq12 i)) qq60
                       have qq62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X c i) (X qq12 i)) qq61
                       have qq71 := fun (qq63 : Probe) (qq64 : NSA.Obj.El qq63.obj → NSA.Obj.El (Sea A)) (qq65 : Plot qq64) => have qq66 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq63 :); have qq67 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) qq12 qq63 :); have qq68 := (Plot.app (Plot.app (@legal_e G κ C qq63) qq66) (Plot.app (Plot.app (l qq63) qq67) qq65) :); have qq69 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) a qq63 :); (Plot.app qq68 (Plot.app (Plot.app (l qq63) qq69) qq65) :)
                       have qq72 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X qq12 i) (X a i)) qq71
                       have qq73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X qq12 i) (X a i)) qq72
                       have qq74 := Sums.add _ (Sums.add _ (Sums.add _ qq40 qq51) qq62) qq73
                       have qq83 := fun (qq75 : Probe) (qq76 : NSA.Obj.El qq75.obj → NSA.Obj.El (Sea A)) (qq77 : Plot qq76) => have qq78 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq75 :); have qq79 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) a qq75 :); have qq80 := (Plot.app (Plot.app (@legal_e G κ C qq75) qq78) (Plot.app (Plot.app (l qq75) qq79) qq77) :); have qq81 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) c qq75 :); (Plot.app qq80 (Plot.app (Plot.app (l qq75) qq81) qq77) :)
                       have qq84 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X a i) (X c i)) qq83
                       have qq85 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X a i) (X c i)) qq84
                       have qq94 := fun (qq86 : Probe) (qq87 : NSA.Obj.El qq86.obj → NSA.Obj.El (Sea A)) (qq88 : Plot qq87) => have qq89 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V qq86 :); have qq90 := (@legal_auto _ _ _
                         (NSA.instAllLegalEl (HFinset A)) (pair p) qq86 :); have qq91 := (Plot.app (Plot.app (@legal_e G κ C qq86) qq89) (Plot.app (Plot.app (l qq86) qq90) qq88) :); have qq92 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) qq12 qq86 :); (Plot.app qq91 (Plot.app (Plot.app (l qq86) qq92) qq88) :)
                       have qq95 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) qq4 qq17 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (pair p) i) (X qq12 i)) qq94
                       have qq96 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval qq26) (fun i => e (X (pair p) i) (X qq12 i)) qq95
                       have qq97 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq27 qq28 _ (@instSupportSupp (Sea A) qq26)
                       have qq98 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ qq29 (Sums.sub _ (Sums.sub _ qq74 qq85) qq96) True.intro qqq0)); intro; exact addGap ..
  have n := d2_nn (lx := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto a J)) ‹Plot x›)) (Plot.app (Plot.app (l J)
    (legal_auto c J)) ‹Plot x›)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (Plot.app (l J) (legal_auto (pair p) J)) ‹Plot x›)) (Plot.app (Plot.app (l J)
    (legal_auto ∅ J)) ‹Plot x›)) (x := fun x => X a x+X c x) (y := fun x => X (pair p) x+X ∅ x)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have qq3 := @Scale.instSmallProdObj _ _ _ qq2 instSmallRootSheet
   have qq4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have qq5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq4)
   have qq6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq3 qq5)
   have qq7 := @tape_nonempty A Reed
   let qq8 := d2 (fun x => X a x + X c x) fun x => X (pair p) x + X ∅ x
   have qq9 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999960 rfl
   have qq10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq10 }
   let qq12 := Tropic.Step.one qq11
   have qq13 := @Iff.mp _ (¬Tropic.Cmp qq11 (Q 5) (Q 509999960) qq12) (@Iff.refl _) (Q_gap qq9)
   have qq14 := Tropic.Step.cmp_link qq11 (Scale.v wave) (Q 509999960) qq12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq13)
   let qq15 := Tropic.Step.cost qq11 (Scale.v pebble)
   have qq16 := @Smooth._proof_1 _ qqi1
   let qq17 := Scale.R.val (gap (X a) (X (pair p)) (X c) (X ∅)) / Scale.R.val m
   let qq18 := Scale.R.val qq8
   let qq19 := Tropic.Op.inv qq11 (Scale.R.val m)
   let qq20 := qq18 / Scale.R.val m
   let qq21 := Scale.R.val (gap (X a) (X (pair p)) (X c) (X ∅))
   have qq22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq23 : (Tropic.Basis qq11) := { base := 13, env := Tropic.fork qq11 5 (Tropic.fork qq11 2 (Tropic.fork qq11 0 (fun h => qq15) (Tropic.fork qq11 1 (fun h => qq12) fun h => Scale.v pebble)) (Tropic.fork qq11 3 (fun h => Q 509999960)
                                         (Tropic.fork qq11 4 (fun h => qq17) fun h => qq18))) (Tropic.fork qq11 8 (Tropic.fork qq11 6 (fun h => qq19) (Tropic.fork qq11 7 (fun h => qq20) fun h => qq21)) (Tropic.fork qq11 9 (fun h =>
     Tropic.Op.sub qq11 qq18 qq21) (Tropic.fork qq11 10 (fun h => 2) fun h => Tropic.Op.sub qq11 2 (Scale.v pebble)))) }
   have qq24 := Tropic.spot_intro qq11 qq23 3 (Q 509999960) 13 rfl rfl
   let qq25 := Tropic.Mag.join qq11 (Q 5) (Scale.v wave)
   have qq26 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq25)
   have qq27 := Tropic.Mag.weak _ _ _ _ _ _ qq24 _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ qq13) qq26
   have qq28 := Tropic.checked qq11 qq23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
   have qq29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) _ _ qq24 qq13 qq14 _ qq27 qq28
   have qq30 := @Iff.mp _ (¬Tropic.Cmp qq11 (Scale.v wave) qq12 qq17) (@Iff.refl _) (@smooth _ _ _ _ _ qqi1 _ _ _ _ h _ _ _ _ r)
   have qq33 := Tropic.spot_intro qq11 qq23 9 (Tropic.Op.sub qq11 qq18 qq21) 13 rfl rfl
   have qq34 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 qq18 qq21)) (Tropic.Op.leSub qq11 qq18 qq21) (@Iff.mp _ _ (@RTrop.le G qq8 _) k)
   have qq40 := @Iff.mp _ (Tropic.Good qq11 true false qq18) (@RTrop.le G 0 qq8) n
   let qq51 := Tropic.Step.two qq11
   have qq57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl)
   have qq58 := Tropic.Mag.ofUnit _ _ qq25 _ (Tropic.Mag.negUnit _ _ _ qq57)
   have qq59 := Tropic.spot_intro qq11 qq23 2 (Scale.v pebble) 13 rfl rfl
   have qq61 := Tropic.Mag.ofUnit _ _ (Scale.v wave) _ (Tropic.Mag.negUnit _ _ _ qq57)
   have qq64 := fun (qq62 : Tropic.Good qq11 false false qq15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq62)
   have qq76 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzPlus qq11 qq23 _ (@Tropic.Lin.rscale qq11 qq23 _ _ (@Tropic.spot_intro qq11 qq23 10 _ 13 rfl rfl) qq12 _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) 1 2
     (@Tropic.Op.castRow qq11 2)) _ (@Tropic.Lin.radd qq11 qq23 _ _ (@Tropic.spot_intro qq11 qq23 11 _ 13 rfl rfl) _ _ qq59 _ _ (@Tropic.spot_intro qq11 qq23 10 _ 13 rfl rfl) (@Tropic.Op.subRow qq11 _ _)))
   have qq77 := Tropic.spot_intro qq11 qq23 11 (Tropic.Op.sub qq11 2 (Scale.v pebble)) 13 rfl rfl
   have qq78 := @Iff.mp _ (Tropic.Good qq11 true true (Tropic.Op.sub qq11 2 (Scale.v pebble))) (Tropic.Op.leSub qq11 2 (Scale.v pebble)) (Scale.two_le (QS 5))
   have qq81 := fun (qq75 : ¬Tropic.Promo qq11 true qq12 (Scale.v pebble)) => have qq79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq59 qq75) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq77 qq78) :); (Tropic.Lin.finish qq11 qq23 true qq12 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Lin.plus _ _ _ _ _ qq76 _ qq79) 1 (@Tropic.checked qq11 qq23 _ 13 rfl rfl)
                                                                                               (Tropic.Step.pos_one qq11) :)
   have qq82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq81)
   have qq83 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq11 qq25)
   have qq84 := Tropic.Mag.weak _ _ _ _ _ _ qq59 _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq51 _ _ qq82 qq14) qq83
   have qq94 := fun (qq1 : ¬Small pebble m qq8) => have qq39 := (fun (qq38 : ¬Tropic.Cmp qq11 (Scale.v pebble) qq12 qq20) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq38) :); have qq43 := (fun (qq37 : Tropic.Good qq11 true true qq18) =>
     have qq41 := (Tropic.Step.prod_left qq11 qq18 qq19 qq20 (Tropic.Op.divRow qq11 qq18 (Scale.R.val m)) (Tropic.Step.sign_zero _ _ qq40 qq37) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq14 qq41 :) :);
     have qq45 := (fun (qq31 : ¬Tropic.Promo qq11 true qq18 qq21) => have qq32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq31 :); have qq35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))) qq32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq33 qq34) :); have qq36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq11 qq23 _ qq18 _
     (@Tropic.Lin.radd qq11 qq23 _ _ (@Tropic.spot_intro qq11 qq23 9 _ 13 rfl rfl) qq21 _ (@Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq18 _ (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl)
     (@Tropic.Op.subRow qq11 qq18 qq21))) _ qq35 :); (Tropic.Lin.finish qq11 qq23 true qq18 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 9))))) qq36 0 (@Tropic.checked qq11 qq23 _ 13 rfl rfl) qq43 :) :); have qq46 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq45) :); have qq50 := (fun (qq47 : Tropic.Good qq11 false false qq18) =>
     have qq48 := (Tropic.Step.prod_left qq11 qq18 qq19 qq20 (Tropic.Op.divRow qq11 qq18 (Scale.R.val m)) qq47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq14 qq48 :) :); have qq55 := (fun
     (qq52 : Tropic.Good qq11 false false qq19) => have qq53 := (Tropic.Step.prod_right _ qq18 _ qq20 (Tropic.Op.divRow qq11 qq18 (Scale.R.val m)) qq52 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq14 qq53 :) :);
     have qq56 := (Tropic.Step.prod_nz qq11 qq21 qq19 qq17 (Tropic.Op.divRow qq11 qq21 (Scale.R.val m)) (Tropic.Step.cmp_link _ qq51 _ _ qq46 qq50) qq55 :); have qq69 := (Tropic.Mag.ofUnit _ _ (Scale.v wave) _
     (@Tropic.Mag.negUnit qq11 qq23 _ (@Tropic.Mag.ofMul qq11 qq23 qq21 _ (Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq19 _ (@Tropic.spot_intro qq11 qq23 6 qq19 13 rfl rfl) qq17 _ (Tropic.spot_intro qq11 qq23 4 qq17 13 rfl rfl)
     (Tropic.Op.divRow qq11 qq21 (Scale.R.val m)) qq56)) :); have qq70 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq46 qq50 (Tropic.Mag.twoMark qq11
     (Scale.v wave)) :); have qq73 := (fun (qq60 : Tropic.Cmp qq11 qq51 qq15 qq12) => have qq65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 0 qq15 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) qq60 qq64
     (Tropic.Mag.twoMark qq11 (Scale.v wave)) :); have qq66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq11 qq23 0 qq15 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq65) (@Tropic.checked qq11 qq23 _ 13 rfl rfl) :);
     have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 7 qq20 13 rfl rfl) (Classical.byContradiction qq39) qq14 qq66 :); have qq68 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq11 qq23 _ _ (@Tropic.Mag.ofMul qq11 qq23 qq18 _ (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl) qq19 _ (@Tropic.spot_intro qq11 qq23 6 qq19 13 rfl rfl) qq20 _ (Tropic.spot_intro qq11 qq23 7 qq20 13 rfl rfl)
     (Tropic.Op.divRow qq11 qq18 (Scale.R.val m)) (@Tropic.Step.cmp_link qq11 _ qq12 qq20 (Classical.byContradiction qq39) qq14))) _ qq67 :); have qq71 := (Tropic.Mag.plus _ _ _ _ qq68 _ (Tropic.Mag.plus _ _ _ _ qq69 _ qq70) :);
     have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 4 qq17 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) qq30 qq56 _ qq71 (@Tropic.checked qq11 qq23 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq72 :) :); have qq74 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq11 qq23 0 qq15 13 rfl rfl) _ _ qq59 (Tropic.Step.cost_ub _ _ qq73) qq64 (Tropic.Mag.twoMark qq11 qq25) :);
     have qq85 := (Tropic.Mag.plus _ _ _ _ qq58 _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq84) :); have qq86 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq11 qq23 0 qq15 13 rfl rfl) _ qq85 (@Tropic.checked qq11 qq23 _ 13 rfl rfl) :);
     have qq87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 7 qq20 13 rfl rfl) (Classical.byContradiction qq39) qq14 qq86 :); have qq88 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq11 qq23 qq25 _ (@Tropic.Mag.ofMul qq11 qq23 qq18 _ (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl) qq19 _ (@Tropic.spot_intro qq11 qq23 6 qq19 13 rfl rfl) qq20 _ (@Tropic.spot_intro qq11 qq23 7 qq20 13 rfl rfl)
     (Tropic.Op.divRow qq11 qq18 (Scale.R.val m)) (@Tropic.Step.cmp_link qq11 _ qq12 qq20 (Classical.byContradiction qq39) qq14))) _ qq87 :); have qq89 := (Tropic.Mag.ofUnit _ _ qq25 _ (@Tropic.Mag.negUnit qq11 qq23 _
     (@Tropic.Mag.ofMul qq11 qq23 qq21 _ (Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq19 _ (@Tropic.spot_intro qq11 qq23 6 qq19 13 rfl rfl) qq17 _ (Tropic.spot_intro qq11 qq23 4 qq17 13 rfl rfl) (Tropic.Op.divRow qq11 qq21
     (Scale.R.val m)) qq56)) :); have qq90 := (Tropic.Mag.weak _ _ _ qq51 _ _ (Tropic.spot_intro qq11 qq23 5 qq18 13 rfl rfl) _ _ (Tropic.spot_intro qq11 qq23 8 qq21 13 rfl rfl) qq46 qq50 (Tropic.Mag.twoMark qq11 qq25) :);
     have qq91 := (Tropic.Mag.plus _ _ _ _ qq88 _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq90) :); have qq92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq11 qq23 4 qq17 13 rfl rfl) _ _
     (Tropic.spot_intro qq11 qq23 1 qq12 13 rfl rfl) qq30 qq56 _ qq91 (@Tropic.checked qq11 qq23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq29 qq92) :)
   exact Classical.byContradiction qq94)

def upcost : ℝˢ := 3*strip

theorem below (a c) (r : Rect a (pair p) c ∅) (k : Quiet m (X a) (X c)) q t (u : strip ≤ t) :
    h.traceCut a q t ≤ h.traceCut (pair p) q (t-upcost) := by
  have l : Legal X := h.lx
  exact (mark_absorb (s:=t-strip) (by linarith only) u
      ((k.reindex (lx := by exact fun I => Plot.app (l I) (legal_auto a I)) (ly := by exact fun I => Plot.app (l I) (legal_auto c I)) q).faces
         (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto c J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
        ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q) J) ‹Plot x›))))).trans
    ((mark_near (s:=t-strip-strip) (by linarith only) (h.link a c r q)).trans
      (mark_light (by unfold upcost; linarith only) (fun _ => h.light _) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto ∅ J)) (Transfer.Prog.plot_read
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q) J) ‹Plot x›)))).2)

omit h [locTier.Small A] in
theorem lanes (p : Pier A) :
    Rect {fst p} (pair p) {snd p} ∅ ∧ Rect {snd p} (pair p) {fst p} ∅ := by
  unfold Rect; (suffices q0 : ∀ {x3 : Type}, ∀ (x4 : Ports x3), @And (∀ (i : x3), @Or (@And (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.a}) i) (@Membership.mem x3 (Finset x3) _ (@insert x3 (Finset x3) (@Finset.instInsert x3 (fun a b =>
                  Classical.propDecidable (a = b))) x4.a ({x4.b})) i)) (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.b}) i) (@Membership.mem x3 (Finset x3) _ ∅ i))) (@And (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.a}) i)
                  (@Membership.mem x3 (Finset x3) _ ∅ i)) (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.b}) i) (@Membership.mem x3 (Finset x3) _ (@insert x3 (Finset x3) (@Finset.instInsert x3 (fun a b => Classical.propDecidable
                  (a = b))) x4.a ({x4.b})) i)))) (∀ (i : x3), @Or (@And (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.b}) i) (@Membership.mem x3 (Finset x3) _ (@insert x3 (Finset x3) (@Finset.instInsert x3 (fun a b => Classical.propDecidable
                  (a = b))) x4.a ({x4.b})) i)) (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.a}) i) (@Membership.mem x3 (Finset x3) _ ∅ i))) (@And (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.b}) i) (@Membership.mem x3 (Finset x3) _ ∅ i))
                  (@Iff (@Membership.mem x3 (Finset x3) _ ({x4.a}) i) (@Membership.mem x3 (Finset x3) _ (@insert x3 (Finset x3) (@Finset.instInsert x3 (fun a b => Classical.propDecidable (a = b))) x4.a ({x4.b})) i)))) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ports (q2 (q4.run i)))
                     (q6 : Rep q4.stage p q5) => have q34 := (fun (q7 : NSA.Obj.El A) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _
                     (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@fst._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q13 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fst p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => (q5 (q8.run i)).a) q11 q12 :);
                     have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ q13 :); have q15 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({fst p}) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => {(q5 (q8.run i)).a}) q11 q14 :);
                     have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q15 q10 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@pair._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q19 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun (i : ShelfModel.Sample) => @insert (q2 (q4.run (q8.run i)))
                     (Finset (q2 (q4.run (q8.run i)))) (@Finset.instInsert (q2 (q4.run (q8.run i))) (fun a b => Classical.propDecidable (a = b))) ((q5 (q8.run i)).a) ({(q5 (q8.run i)).b})) q11 q18 :);
                     have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q19 q10 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@snd._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11 (@Rep.reidx _ _ _ p q5 q6 q8)) :); have q23 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (snd p) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => (q5 (q8.run i)).b) q11 q22 :);
                     have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (snd p)) _ q23 :); have q25 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({snd p}) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => {(q5 (q8.run i)).b}) q11 q24 :);
                     have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q7 _ q9 q25 q10 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@HFinset.instEmptyCollectionEl._proof_1 A) _ q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ ∅ _ (fun i => ∅) q11 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.2) A _ q7 _ q9 q29 q10 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q30 :); have q32 := (Transfer.tr_and _ _ _ _ (Transfer.tr_iff _ _ _ _ q17 q21) (Transfer.tr_iff _ _ _ _ q27 q31) :);
                     (Transfer.tr_or _ _ _ _ q32 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_iff _ _ _ _ _ q17 q31) (@Transfer.tr_iff _ _ _ _ _ q27 q21)) :) :); have q35 := (@Transfer.tr_all q4.stage A (fun i => q2 (q4.run i)) (fun
                     (i : NSA.Obj.El A) => (Membership.mem (γ := NSA.Obj.El (HFinset A)) {fst p} i ↔ i ∈ pair p) ∧ (Membership.mem (γ := NSA.Obj.El (HFinset A)) {snd p} i ↔ Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i) ∨ (Membership.mem
                     (γ := NSA.Obj.El (HFinset A)) {fst p} i ↔ Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i) ∧ (Membership.mem (γ := NSA.Obj.El (HFinset A)) {snd p} i ↔ i ∈ pair p)) (fun (i : ShelfModel.Sample) => fun (x12 : q2
                     (q4.run i)) => @Or (@And (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).a}) x12) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i)))
                     (@Finset.instInsert (q2 (q4.run i)) (fun a b => Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x12)) (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).b}) x12) (@Membership.mem (q2
                     (q4.run i)) (Finset (q2 (q4.run i))) _ ∅ x12))) (@And (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).a}) x12) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ∅ x12)) (@Iff
                     (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).b}) x12) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i))) (@Finset.instInsert (q2
                     (q4.run i)) (fun a b => Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x12)))) (Rep.reidx q3 q4) q34 :); have q62 := (fun (q36 : NSA.Obj.El A) (q37 : Reidx q4.stage) (q38 : (i : ShelfModel.Sample) → q2
                     (q4.run (q37.run i))) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage)
                     (Rep.reidx (Rep.reidx q3 q4) q37) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@snd._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q40 (@Rep.reidx _ _ _ p q5 q6 q37)) :);
                     have q42 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (snd p) (fun i =>
                     ⟨PUnit.unit, q2 (q4.run (q37.run i))⟩) (fun i => (q5 (q37.run i)).b) q40 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (snd p)) _ q42 :);
                     have q44 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({snd p})
                     (fun i => ⟨PUnit.unit, q2 (q4.run (q37.run i))⟩) (fun i => {(q5 (q37.run i)).b}) q40 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q36 _ q38 q44 q39 :); have q46 := (Transfer.Prog.tr_readProp _
                     (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q40 (@Rep.reidx _ _ _ p q5 q6 q37)) :);
                     have q48 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p)
                     (fun i => ⟨PUnit.unit, q2 (q4.run (q37.run i))⟩) (fun (i : ShelfModel.Sample) => @insert (q2 (q4.run (q37.run i))) (Finset (q2 (q4.run (q37.run i)))) (@Finset.instInsert (q2 (q4.run (q37.run i))) (fun a b =>
                     Classical.propDecidable (a = b))) ((q5 (q37.run i)).a) ({(q5 (q37.run i)).b})) q40 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q36 _ q38 q48 q39 :); have q50 := (Transfer.Prog.tr_readProp _
                     (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@fst._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q40 (@Rep.reidx _ _ _ p q5 q6 q37)) :);
                     have q52 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) A (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fst p) (fun i =>
                     ⟨PUnit.unit, q2 (q4.run (q37.run i))⟩) (fun i => (q5 (q37.run i)).a) q40 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A (fst p)) _ q52 :);
                     have q54 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) ({fst p})
                     (fun i => ⟨PUnit.unit, q2 (q4.run (q37.run i))⟩) (fun i => {(q5 (q37.run i)).a}) q40 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q36 _ q38 q54 q39 :); have q56 := (Transfer.Prog.tr_readProp _
                     (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ ∅ _ (fun i => ∅) q40 (@Transfer.Prog.rep_read _ _ _ _ _ _
                     (@HFinset.instEmptyCollectionEl._proof_1 A) _ q40) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q36 _ q38 q57 q39 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q58 :);
                     have q60 := (Transfer.tr_and _ _ _ _ (Transfer.tr_iff _ _ _ _ q46 q50) (Transfer.tr_iff _ _ _ _ q56 q59) :); (Transfer.tr_or _ _ _ _ q60 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_iff _ _ _ _ _ q46 q59)
                     (@Transfer.tr_iff _ _ _ _ _ q56 q50)) :) :); have q63 := (@Transfer.tr_all q4.stage A (fun i => q2 (q4.run i)) (fun (i : NSA.Obj.El A) => (Membership.mem (γ := NSA.Obj.El
                     (HFinset A)) {snd p} i ↔ i ∈ pair p) ∧ (Membership.mem (γ := NSA.Obj.El (HFinset A)) {fst p} i ↔ Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i) ∨ (Membership.mem (γ := NSA.Obj.El
                     (HFinset A)) {snd p} i ↔ Membership.mem (γ := NSA.Obj.El (HFinset A)) ∅ i) ∧ (Membership.mem (γ := NSA.Obj.El (HFinset A)) {fst p} i ↔ i ∈ pair p)) (fun (i : ShelfModel.Sample) => fun (x14 : q2 (q4.run i)) => @Or (@And
                     (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).b}) x14) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i))) (@Finset.instInsert (q2
                     (q4.run i)) (fun a b => Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x14)) (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).a}) x14) (@Membership.mem (q2 (q4.run i)) (Finset (q2
                     (q4.run i))) _ ∅ x14))) (@And (@Iff (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).b}) x14) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ ∅ x14)) (@Iff (@Membership.mem (q2
                     (q4.run i)) (Finset (q2 (q4.run i))) _ ({(q5 i).a}) x14) (@Membership.mem (q2 (q4.run i)) (Finset (q2 (q4.run i))) _ (@insert (q2 (q4.run i)) (Finset (q2 (q4.run i))) (@Finset.instInsert (q2 (q4.run i)) (fun a b =>
                     Classical.propDecidable (a = b))) ((q5 i).a) ({(q5 i).b})) x14)))) (Rep.reidx q3 q4) q62 :); have q65 := (fun (q64 : ShelfModel.Sample) => @q0 (q2 (q4.run q64)) (q5 q64) :); have q66 := (Transfer.finish _ _
                     (Transfer.tr_and _ _ _ _ q35 q63) q65 :); (Transfer.doneBase q4.stage _ q66 :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2
                     (@Transfer.Prog.models_empty q1) q3)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
                   exact Transfer.doneClose _ _ q71); clear A lanes p; intro A p); simp; have := p.ab; grind

theorem first (q t) (u : strip ≤ t) :
    h.traceCut {fst p} q t ≤ h.traceCut (pair p) q (t-upcost) :=
  h.below _ _ (lanes p).1 h.q12 q t u

theorem second (q t) (u : strip ≤ t) :
    h.traceCut {snd p} q t ≤ h.traceCut (pair p) q (t-upcost) :=
  h.below _ _ (lanes p).2 h.q21 q t u

theorem over (q t s) (u : 2*s + 2*strip ≤ t) :
    h.traceCut (pair p) q t ≤ h.traceCut {fst p} q s ⊔ h.traceCut {snd p} q s := by
  have l : Legal X := h.lx
  have v := h.link _ _ (lanes p).1 q
  rw [d2_sym] at v
  exact (mark_light (s:=t-strip) (by linarith only)
    (fun _ => h.light _) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto ∅ J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
      ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Sea A) (Sea A))
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Sea A)) (Sea A)) q) J) ‹Plot x›)))).1.trans
      ((mark_near (s:=2*s) (by linarith only [u]) v).trans (mark_join le_rfl))

theorem braided (q t) :
    h.traceCut (pair p) (hetrans q (align (braid p))) t ≤ h.traceCut (pair p) q (t-strip) := by
  apply mark_near (by linarith only)
  have l : Legal X := h.lx
  rw [d2_sym]
  simp_rw [hetrans_apply]
  rw [compose (lx := by exact fun I => Plot.app (l I) (legal_auto (pair p) I)) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (legal_auto (pair p) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tape A Reed) (Tape A Reed)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tape A Reed)) (Tape A Reed)) (align (braid p))) J) ‹Plot x›))) _ (fun x => X (pair p) (align (braid p) x)) q]
  change Small _ _ (cost _ _)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
   have qq3 := @Scale.instSmallProdObj _ _ _ qq2 instSmallRootSheet
   have qq4 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
   have qq5 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qqi1) (@instAirOfSmallRoot _ qq4)
   have qq6 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ qq3 qq5)
   have qq7 := @tape_nonempty A Reed
   have qq8 := @Nat.le_of_ble_eq_true (Nat.succ 5) 509999960 rfl
   have qq9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq9 }
   let qq11 := Tropic.Step.one qq10
   have qq12 := @Iff.mp _ (¬Tropic.Cmp qq10 (Q 5) (Q 509999960) qq11) (@Iff.refl _) (Q_gap qq8)
   have qq13 := Tropic.Step.cmp_link qq10 (Scale.v wave) (Q 509999960) qq11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq12)
   let qq14 := Tropic.Step.cost qq10 (Scale.v pebble)
   have qq15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq16 := Tropic.spot_intro qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) 1 qq11 11 rfl rfl
   have qq17 := Tropic.spot_intro qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) 3 (Q 509999960) 11 rfl rfl
   have qq18 := Tropic.Mag.rootMark qq10 (Tropic.Mag.join qq10 (Q 5) (Scale.v wave))
   have qq19 := Tropic.Mag.weak _ _ _ _ _ _ qq17 _ _ qq16 (And.right (QS_cmp 509999960)) (Tropic.Step.cmp_z _ _ _ _ qq12) (Tropic.Mag.rightMark _ _ _ _ qq18)
   have qq20 := Tropic.checked qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have qq21 := Tropic.Mag.forceOut _ _ _ _ _ _ qq16 _ _ qq17 qq12 qq13 _ qq19 qq20
   let qq26 := Tropic.Step.two qq10
   have qq29 := fun (qq27 : Tropic.Good qq10 false false qq14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq27)
   have qq36 := Tropic.spot_intro qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) 0 qq14 11 rfl rfl
   have qq37 := Tropic.spot_intro qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) 2 (Scale.v pebble) 11 rfl rfl
   have qq38 := Tropic.Mag.twoMark qq10 (Tropic.Mag.join qq10 (Q 5) (Scale.v wave))
   have qq41 := Tropic.Lin.ofZero _ _ true qq11 _ (@Tropic.Lin.rzPlus qq10 _ _ (@Tropic.Lin.rscale qq10 _ _ _ (@Tropic.spot_intro qq10 _ 5 _ 11 rfl rfl) qq11 _ qq16 1 2 (@Tropic.Op.castRow qq10 2)) _ (@Tropic.Lin.radd qq10 _ _ _
     (@Tropic.spot_intro qq10 _ 6 _ 11 rfl rfl) _ _ qq37 _ _ (@Tropic.spot_intro qq10 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow qq10 _ _)))
   have qq42 := Tropic.spot_intro qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960)
     fun h => Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) 6 (Tropic.Op.sub qq10 2 (Scale.v pebble)) 11 rfl rfl
   have qq43 := @Iff.mp _ (Tropic.Good qq10 true true (Tropic.Op.sub qq10 2 (Scale.v pebble))) (Tropic.Op.leSub qq10 2 (Scale.v pebble)) (Scale.two_le (QS 5))
   have qq46 := fun (qq40 : ¬Tropic.Promo qq10 true qq11 (Scale.v pebble)) => have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq37 qq40) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq42 qq43) :);
     (Tropic.Lin.finish qq10 ({ base := 11, env := Tropic.fork qq10 2 (Tropic.fork qq10 0 (fun h => qq14) (Tropic.fork qq10 1 (fun h => qq11) fun h => Scale.v pebble)) (Tropic.fork qq10 4 (Tropic.fork qq10 3 (fun h => Q 509999960) fun h =>
        Scale.R.val (cost (X (pair p)) (align (braid p)) / m)) (Tropic.fork qq10 5 (fun h => 2) fun h => Tropic.Op.sub qq10 2 (Scale.v pebble))) }) true qq11 true (Tropic.Pack.spot (Nat.pow 11 1)) qq16 (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
        (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
        (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq44) 1 (@Tropic.checked qq10 _ _ 11 rfl rfl) (Tropic.Step.pos_one qq10) :)
   have qq47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq46)
   have qq48 := Tropic.Mag.weak _ _ _ _ _ _ qq37 _ _ qq16 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq26 _ _ qq47 qq13) (@Tropic.Mag.leftMark qq10 _ _ _ qq18)
   have qq54 := fun (qq1 : ¬Small pebble m (cost (X (pair p)) (align (braid p)))) => have qq23 := (fun (qq22 : ¬Tropic.Cmp qq10 (Scale.v pebble) qq11 (Scale.R.val (cost (X (pair p)) (align (braid p)) / m))) => qq1 (@Iff.mpr _ _
     (@Iff.refl _) qq22) :); have qq24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23) qq13 :); have qq35 := (fun (qq25 : Tropic.Cmp qq10 qq26 qq14 qq11) => have qq30 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro qq10 _ 0 qq14 11 rfl rfl) _ _ qq16 qq25 qq29 (Tropic.Mag.twoMark qq10 (Scale.v wave)) :); have qq31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq10 _ _ _ (@Tropic.Mag.negUnit qq10 _ _
     (@Tropic.Mag.ofOne qq10 _ _ qq16))) _ qq30 :); have qq32 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq10 _ 0 qq14 11 rfl rfl) _ qq31 (@Tropic.checked qq10 _ _ 11 rfl rfl) :);
     have qq33 := (Tropic.Mag.weak _ _ _ _ _ _ qq16 _ _ (@Tropic.spot_intro qq10 _ 4 _ 11 rfl rfl) (Classical.byContradiction qq23) qq13 qq32 :); have qq34 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq10 _ 4 _ 11 rfl rfl) _ _ qq16 (@Iff.mp _ _ (@Iff.refl _) (@Surf.gate G κ C V A qqi1 _ f X m (@surf G κ C V A qqi1 p f X m h) _ _ (@gate G κ C V A qqi1 p f X m h) (@Pier.pure A p))) qq24 _ qq33
     (@Tropic.checked qq10 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq34 :) :); have qq39 := (Tropic.Mag.weak _ _ _ qq26 _ _ qq36 _ _ qq37 (Tropic.Step.cost_ub _ _ qq35) qq29 qq38 :); have qq49 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq10 _ _ _ (@Tropic.Mag.negUnit qq10 _ _ (@Tropic.Mag.ofOne qq10 _ _ qq16))) _ (Tropic.Mag.plus _ _ _ _ qq39 _ qq48) :); have qq50 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq10 _ 0 qq14 11 rfl rfl) _ qq49 (@Tropic.checked qq10 _ _ 11 rfl rfl) :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ qq16 _ _ (@Tropic.spot_intro qq10 _ 4 _ 11 rfl rfl) (Classical.byContradiction qq23) qq13 qq50 :);
     have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq10 _ 4 _ 11 rfl rfl) _ _ qq16 (@Iff.mp _ _ (@Iff.refl _) (@Surf.gate G κ C V A qqi1 _ f X m (@surf G κ C V A qqi1 p f X m h) _ _ (@gate G κ C V A qqi1 p f X m h)
     (@Pier.pure A p))) qq24 _ qq51 (@Tropic.checked qq10 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq21 qq52) :)
   exact Classical.byContradiction qq54)
