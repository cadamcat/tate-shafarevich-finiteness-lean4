-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Altitude
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Clear
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

omit [PrismAPI] in
lemma runs_zero : z.runs 0 = 0 := by (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (Nat.cast capture)) 0 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q4 := z.n
                                         have q5 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast 0) (hnatCast q4)
                                         have q17 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                           have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 0) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast 0) _ (fun i => Nat.cast 0)
                                           (@Transfer.Prog.models_empty q1) q7 :); have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                           (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q8 q10 :); have q12 := (Transfer.tr_eq _ _ (runs z 0) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q11) (@Transfer.tr_std q1 ℝ 0) :);
                                           have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                         exact Transfer.doneClose _ _ q17); intro capture); simp

omit [PrismAPI] in
lemma runs_slot (s : Slot) : z.runs (s.m z.n) =ₐ[z.G.v] s.t := by
  unfold runs
  rw [← ratioBill, ← hintCast_hnatCast]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   let q4 : (Hy ℝ) := hnatCast q2.n
   let q5 := hintCast (hnatCast (ratioBill z s)) / q4
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Op.inv q7 q4
   let q9 := Tropic.Op.sub q7 q5 (Slot.t s + 1 / q4)
   let q10 := Tropic.Step.one q7
   let q11 := q5 - Slot.t s
   let q12 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 (Slot.t s) q5) (Tropic.fork q7 1 (fun h => q5) fun h => Slot.t s)) (Tropic.fork q7 4 (Tropic.fork q7 3
                                      (fun h => 1 / q4) fun h => q8) (Tropic.fork q7 5 (fun h => Slot.t s + 1 / q4) fun h => q9))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q3) (Tropic.fork q7 8 (fun h => q10)
     fun h => q3)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => hnatCast q2.T ^ 4) fun h => q4) (Tropic.fork q7 12 (fun h => q11) fun h => hnatCast q2.T))) }
   have q13 := Tropic.Op.scaleMul _ _ _ (1 / q4) _ _ (Tropic.Op.divRow q7 q10 q4) (Tropic.Op.oneRow q7)
   have q14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q12 3 (1 / q4) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) _ _ q13
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q12 0 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q5 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 (Slot.t s) 29 rfl rfl) (Tropic.Op.subRow q7 (Slot.t s) q5)
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (Tropic.spot_intro q7 q12 2 (Slot.t s) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 (1 / q4) 29 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 5 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q12 q9 _ (@Tropic.spot_intro q7 q12 6 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 5 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q7 q12 1 q5 29 rfl rfl)
     (@Tropic.Op.subRow q7 q5 _)))
   let q19 := Tropic.Step.two q7
   let q21 := Scale.v q2.sharp
   have q22 := @Iff.mp _ (¬Tropic.Cmp q7 q21 (hnatCast q2.T) q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q24 := fun (q20 : (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :)) => have q23 := (@Iff.mp (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q7 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q20 :); (Tropic.Step.cmp_z _ _ _ _ q22 q23 :)
   have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl)
   have q26 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q25) 5
   have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q4 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q28 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q12 11 q4 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q27)
   have q29 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q28)
   have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q33 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q34 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q10 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
   have q35 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q25)
   have q37 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q25)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q32))
   have q39 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q3 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q46 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) 29 rfl rfl
   have q48 := fun (q36 : Tropic.Cmp q7 q19 (Tropic.Step.cost q7 q3) q10) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) q36 q39
     (Tropic.Mag.rootMark q7 q19) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q40) (@Tropic.checked q7 q12 _ 29 rfl rfl) :);
     have q42 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q7 q12 q19 q19 q3 _ (Tropic.spot_intro q7 q12 9 q3 29 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q7 q19)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q25) _ q43 :);
     have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 9 q3 29 rfl rfl) q45 q34 _ q44 q46 :); (Tropic.Mag.finish _ _ q47 :)
   have q49 := Tropic.Mag.weak _ _ _ q19 _ _ (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 9 q3 29 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q39 (Tropic.Mag.twoMark q7 q21)
   have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 9 q3 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q7 q21)
   have q51 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50)
   have q52 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q12 7 _ 29 rfl rfl) _ q51 (@Tropic.checked q7 q12 _ 29 rfl rfl)
   have q55 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q7 q12 _ (@Tropic.Mag.ofPow q7 q12 _ _ (@Tropic.spot_intro q7 q12 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 10 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q7 q21 _ q10 q22)))
   have q56 := Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.times q7 q12 q21 _ (@Tropic.Mag.strong q7 q12 q21 q21 q10 _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 13 _ 29 rfl rfl) q22 q34) 4)
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (Tropic.spot_intro q7 q12 2 (Slot.t s) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 (1 / q4) 29 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 5 _ 29 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _ (Tropic.spot_intro q7 q12 6 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 5 _ 29 rfl rfl) q5 _
     (Tropic.spot_intro q7 q12 1 q5 29 rfl rfl) (@Tropic.Op.subRow q7 q5 _)))
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 12 q11 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 (Slot.t s) 29 rfl rfl) q5 _
     (Tropic.spot_intro q7 q12 1 q5 29 rfl rfl) (@Tropic.Op.subRow q7 q5 _)) _ q14) _ q58
   have q80 := Tropic.spot_intro q7 q12 0 (Tropic.Op.sub q7 (Slot.t s) q5) 29 rfl rfl
   have q81 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q5)) (Tropic.Op.leSub q7 (Slot.t s) q5) (@And.left _ _ (@ratioBill_load z s))
   have q89 := fun (q1 : ¬AlmostEq q3 q5 (Slot.t s)) => have q31 := (fun (q30 : ¬Tropic.Cmp q7 q3 q10 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) _ _
     (Tropic.spot_intro q7 q12 12 q11 29 rfl rfl) (Classical.byContradiction q31) q34 q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q29 _ q53) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) q34 :); have q66 := (fun (q60 : Tropic.Cmp q7 q19 q11 q8) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 12 q11 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) q60 q61
     (Tropic.Mag.twoMark q7 q21) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q12 q21 _ (@Tropic.Mag.strong q7 q12 q21 q21 q10 _ (Tropic.spot_intro q7 q12 8 q10 29 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 13 _ 29 rfl rfl) q22 q34) 4) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q63) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q12 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 11 q4 29 rfl rfl) q27 q24 _ q64 (@Tropic.checked q7 q12 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) q66 :); have q72 := (fun (q57 : ¬Tropic.Cmp q7 q19 q11 q9) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 6 q9 29 rfl rfl) q57 :);
     have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) q67 (Tropic.Pack.spot (Nat.pow 29 6)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q59) _ q69 :);
     (Tropic.Lin.finish q7 q12 false q11 false (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q7 q12 12 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 29 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
     (Nat.pow 29 6)))) q70 0 (@Tropic.checked q7 q12 _ 29 rfl rfl) q61 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 12 q11 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 q9 29 rfl rfl)
     (Classical.byContradiction q72) q61 (Tropic.Mag.twoMark q7 q21) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q61 :); have q78 := (fun (q18 : Tropic.Cmp q7 q19 q9 q8) =>
     have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 6 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) q18 q74 (Tropic.Mag.twoMark q7 q21) :); have q76 := (Tropic.Mag.plus _ _ _ _ q56 _
     (Tropic.Mag.plus _ _ _ _ q73 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q12 11 q4 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Settings.bounds q2))) q24 _ (Tropic.Mag.plus _ _ _ _ q54 _ q76) (@Tropic.checked q7 q12 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q12 4 q8 29 rfl rfl) q78 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) _ q82 :); have q87 := (fun (q84 : Tropic.Good q7 true false q9) => have q85 := (Tropic.Step.sign_zero _ _ q84
     (@Iff.mp _ _ (@Tropic.Op.leSub q7 q5 _) (@And.right _ _ (@ratioBill_load z s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q61 q85 :) :);
     (Tropic.Lin.finish q7 q12 true q9 false (Tropic.Pack.spot (Nat.pow 29 6)) (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) q83 0 (@Tropic.checked q7 q12 _ 29 rfl rfl) q87 :)
   exact Classical.byContradiction q89)

omit [PrismAPI] in
lemma cast_fullBill (s) (p) :
    (z.fullBill s p : ℝˢ) =
      ((z.sepBill s p : ℤˢ) : ℝˢ) + ((z.ratioBill s : ℤˢ) : ℝˢ) := by
  rw [fullBill,hintCast_add]

include hs

lemma density_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h)
    (a) (c : z.Cell p) (hc : c.Lit s) :
    z.density (z.gust d ◃ z.berth s a) (z.berth s a) c =ₐ[z.G.v] h * s.t := by
  rw [←z.delta_eq (z.gust_le ..),delta_gust,hc.panes]
  exact (b c).mul (z.runs_slot s) (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 := Scale.v z.G
                                       let q3 := Cell.height c (ieval d c)
                                       have q4 := And.right (And.right (Settings.gaps z.toSettings))
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) z.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                       have q9 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q7 (And.left (And.right q4)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                       have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q7 (q3 - h)) (@Iff.refl _) (b c)
                                       have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 => h) }) 3 h 7 rfl rfl
                                       have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 => h) }) 0 q7 7 rfl rfl
                                       have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 => h) }) 2 (q3 - h) 7 rfl rfl
                                       have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 => h) }) 1 q3 7 rfl rfl
                                       have q33 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 => h) }) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                       have q35 := fun (q1 : ¬Grow q2 q3 1) => have q19 := (fun (q12 : Tropic.Promo q6 true q3 h) => have q13 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ (Tropic.Step.promo_cmp _ _ _ _ q12)
                                         (Tropic.Step.cmp_z q6 q2 q3 q7 q1) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 md q13 (Tropic.Mag.rootMark q6 q2) :); have q17 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _
                                         (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q14 (Tropic.Step.promo_cmp _ _ _ _ q12) (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (Tropic.Mag.twoMark q6 q2) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q18 :) :); have q25 := (fun (q23 : Tropic.Good q6 true true q3) => have q24 := (Tropic.Step.sign_zero q6 q3 (@Cell.height_nonneg qi1 z p c (ieval d c)) q23 :);
                                         (Tropic.Step.cmp_z q6 q2 q3 q7 q1 q24 :) :); have q27 := (fun (q11 : ¬Tropic.Promo q6 true q3 (q3 - h)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q11) :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) h _ (@Tropic.spot_intro q6 _ 3 h 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl)
                                         (@Tropic.Op.subRow q6 q3 h))) _ q21 :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h_1 => q3 - h) fun h_1 =>
                                         h) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot
                                         (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q22 0
                                         (@Tropic.checked q6 _ _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ q28
                                         (Tropic.Step.cmp_z q6 q2 q3 q7 q1) :); have q30 := (Tropic.Mag.strong _ _ q2 _ _ _ q20 _ _ q15 q10 q29 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q6 _ q2 _ q3 _
                                         (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q20 q28 (Tropic.Step.cmp_z q6 q2 q3 q7 q1) (Tropic.Mag.twoMark q6 q2)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q32 q1 q9 _ q31 q33 :);
                                         (Tropic.Mag.finish _ _ q34 :)
                                       exact Classical.byContradiction q35)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 := z.toSettings
                                                                                  let q3 := Scale.v q2.G
                                                                                  let q4 := runs z (Slot.m s q2.n)
                                                                                  have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                  let q8 := Tropic.Step.one q7
                                                                                  have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Params.d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                  have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                  let q11 := slotCap z
                                                                                  have q12 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q11) (floorWide z))
                                                                                    (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                  have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                                                  have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                                                  have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                  let q16 := Tropic.Op.sub q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                  let q17 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q11
                                                                                  let q18 := Tropic.Op.sub q7 (Slot.t s) q11
                                                                                  let q19 := Tropic.Op.sub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                                                                                  let q20 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4)
                                                                                                                     (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q11) (Tropic.fork q7 3 (fun h => q11) fun h => q16))) (Tropic.fork q7 7
                                                                                                                     (Tropic.fork q7 5 (fun h => floorWide z) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (floorWide z)) fun h => Scale.v
                                                                                                                     (Params.d z))) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 (Scale.v (Params.d z))) (Tropic.fork q7 9 (fun h => q2.bar)
                                                                                                                     fun h => Scale.v q2.h)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => Tropic.Step.cost q7
                                                                                    (Scale.v q2.h)) fun h => q3) (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 q3) (Tropic.fork q7 14 (fun h => q17) fun h => HB.b (Slot.I s))))
                                                                                    (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q18) (Tropic.fork q7 17 (fun h => Slot.t s) fun h => q4 - Slot.t s)) (Tropic.fork q7 19 (fun h => q19)
                                                                                    (Tropic.fork q7 20 (fun h => HB.a (Slot.I s)) fun h => 2 * Slot.a s)))) }
                                                                                  have q21 := Tropic.spot_intro q7 q20 2 (Tropic.Step.cost q7 q11) 29 rfl rfl
                                                                                  have q22 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                                                  have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 29 rfl rfl))) _ q22
                                                                                  have q24 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                  let q25 := Tropic.Step.two q7
                                                                                  have q26 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q11) (floorWide z))
                                                                                    (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                  have q27 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q24) q26
                                                                                  have q29 := Tropic.spot_intro q7 q20 15 (HB.b (Slot.I s)) 29 rfl rfl
                                                                                  have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) _ _ q29 (Tropic.Op.subRow q7
                                                                                    (HB.b (Slot.I s)) q11)
                                                                                  have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) q11 _
                                                                                    (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 17 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ q11))) _ (@Tropic.Lin.rzNeg q7 q20 _
                                                                                    (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 18 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 17 _ 29 rfl rfl) q4 _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                                                                                  have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q19 _ (@Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) _ _
                                                                                    (@Tropic.spot_intro q7 q20 20 _ 29 rfl rfl) _ _ q29 (@Tropic.Op.subRow q7 _ _))) 2
                                                                                  have q33 := Tropic.spot_intro q7 q20 21 (2 * Slot.a s) 29 rfl rfl
                                                                                  have q34 := Tropic.spot_intro q7 q20 20 (HB.a (Slot.I s)) 29 rfl rfl
                                                                                  have q35 := Tropic.Op.scaleMul q7 2 (HB.a (Slot.I s)) (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q7 2)
                                                                                  have q36 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q33 _ _ q34 _ _ q35)
                                                                                  have q37 := Tropic.Op.subRow q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                  have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) _ _ q33 _ _ q29 q37
                                                                                  have q39 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                                                                                  have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ q39
                                                                                  have q46 := Tropic.Op.ltNot q7 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                                                                                  have q48 := fun (q45 : ¬Tropic.Good q7 true false q19) => Iff.mp q46 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _)
                                                                                    (@Tropic.Step.sign_cover q7 q19 q45))
                                                                                  have q49 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) (Classical.byContradiction q48)
                                                                                  have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 19)) q49 2
                                                                                  have q51 := Tropic.Op.leSub q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                  have q52 := @Iff.mp _ (Tropic.Good q7 true true q16) q51 (b_le s)
                                                                                  have q53 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) q52
                                                                                  have q54 := Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q53
                                                                                  have q67 := Tropic.spot_intro q7 q20 5 (floorWide z) 29 rfl rfl
                                                                                  have q68 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                  have q69 := Tropic.spot_intro q7 q20 6 (Tropic.Step.cost q7 (floorWide z)) 29 rfl rfl
                                                                                  have q70 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                  have q71 := Tropic.Mag.weak _ _ _ q25 _ _ q67 _ _ q69 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q70) q26
                                                                                  have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q20 _ _ _ (@Tropic.spot_intro q7 q20 6 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _
                                                                                    (Tropic.Mag.leftMark _ _ _ _ q13))) _ q71
                                                                                  have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl))) _ q72
                                                                                  have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ q67 q68 q10 _ q73 (@Tropic.checked q7 q20 _ 29 rfl rfl)
                                                                                  have q75 := Tropic.spot_intro q7 q20 7 (Scale.v (Params.d z)) 29 rfl rfl
                                                                                  have q76 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide z) (Scale.v (Params.d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                  have q77 := Tropic.spot_intro q7 q20 8 (Tropic.Step.cost q7 (Scale.v (Params.d z))) 29 rfl rfl
                                                                                  have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (Scale.v (Params.d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                  have q79 := Tropic.Mag.weak _ _ _ q25 _ _ q75 _ _ q77 (Tropic.Step.cost_lb q7 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q78) q26
                                                                                  have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q20 _ _ _ (@Tropic.spot_intro q7 q20 8 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q13)) _ q79
                                                                                  have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl))) _ q80
                                                                                  have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ q75 q76 q10 _ q81 (@Tropic.checked q7 q20 _ 29 rfl rfl)
                                                                                  have q85 := Tropic.spot_intro q7 q20 10 (Scale.v q2.h) 29 rfl rfl
                                                                                  have q86 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                                  have q87 := Tropic.Mag.weak _ _ _ q25 _ _ q85 _ _ (@Tropic.spot_intro q7 q20 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h))
                                                                                    (Tropic.Step.cmp_z _ _ _ _ q86) q26
                                                                                  have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q20 _ _ _ (@Tropic.spot_intro q7 q20 11 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q12)) _ q87
                                                                                  have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl))) _ q88
                                                                                  have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ q85 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                    (@And.right _ _ q5))) q10 _ q89 (@Tropic.checked q7 q20 _ 29 rfl rfl)
                                                                                  have q91 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                                  have q92 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q20 12 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 13 _ 29 rfl rfl)
                                                                                    (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q91) q26
                                                                                  have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q20 _ q3 _ (@Tropic.spot_intro q7 q20 13 _ 29 rfl rfl)
                                                                                    (@Tropic.Mag.leftMark q7 _ q3 q11 q14)) _ q92
                                                                                  have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 _ _ (@Tropic.Mag.ofOne q7 q20 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl))) _ q93
                                                                                  have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 12 q3 29 rfl rfl) (@Iff.mp _ _
                                                                                    (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q94 (@Tropic.checked q7 q20 _ 29 rfl rfl)
                                                                                  have q102 := Tropic.spot_intro q7 q20 17 (Slot.t s) 29 rfl rfl
                                                                                  have q104 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                                                                  have q106 := fun (q103 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q104 (Slot.t_pos s)
                                                                                    (Tropic.Step.sign_cover _ _ q103)
                                                                                  have q107 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q102 (Classical.byContradiction q106)
                                                                                  have q138 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q11) (@And.left _ _ hs)
                                                                                  have q139 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) q138
                                                                                  have q140 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) q52
                                                                                  have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q140
                                                                                  have q144 := fun (q142 : Tropic.Good q7 true true q19) => Iff.mp q46 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _) q142)
                                                                                  have q146 := fun (q135 : ¬Tropic.Promo q7 true q19 q11) => have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q19 _ (@Tropic.Lin.rzPlus q7 q20 _
                                                                                    (@Tropic.Lin.rzPlus q7 q20 _ q30 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q136 :);
                                                                                    (Tropic.Lin.finish q7 q20 true q19 true (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 29 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Lin.plus _ _ _ _ _ q137 _ q141) 1 (@Tropic.checked q7 q20 _ 29 rfl rfl) q144 :)
                                                                                  have q147 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146)
                                                                                  have q149 := Tropic.Op.leSub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                                                                                  have q151 := fun (q148 : Tropic.Good q7 false false q19) => have q150 := (@Iff.mpr _ (Tropic.Good q7 true true q19) q149
                                                                                    (Tropic.Step.of_zero _ _ true q148) :); (Iff.mp q46 (HB.lt (Slot.I s)) q150 :)
                                                                                  have q152 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q147 q151 q26
                                                                                  have q171 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) q138
                                                                                  have q172 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) (Classical.byContradiction q48)
                                                                                  have q173 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 19)) q172 2
                                                                                  have q174 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q171 _ q173
                                                                                  have q183 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))))) 29 rfl rfl
                                                                                  have q188 := fun (q1 : ¬Grow q3 q4 1) => have q97 := (fun (q41 : Tropic.Cmp q7 q25 q4 q17) => have q58 := (fun (q55 : Tropic.Good q7 true false q17) =>
                                                                                    have q56 := (Tropic.Step.sign_zero _ _ q55 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q11) (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q41
                                                                                    (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q56 :) :); have q60 := (fun (q42 : ¬Tropic.Promo q7 true q17 q11) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q17 _ (@Tropic.Lin.rzPlus q7 q20 _
                                                                                    (@Tropic.Lin.rzPlus q7 q20 _ q30 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q43 :);
                                                                                    (Tropic.Lin.finish q7 q20 true q17 false (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 29 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 2)
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q54) 0 (@Tropic.checked q7 q20 _ 29 rfl rfl) q58 :) :);
                                                                                    have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ q41
                                                                                    (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :); have q63 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q61 q62 q26 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q25 q4 _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q17 _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) q41 (@Tropic.Step.cmp_z q7 q3 q4 q8 q1) q26) _ q63 :);
                                                                                    have q65 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q27 _ q64) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q1 q10 _ q65 (@Tropic.checked q7 q20 _ 29 rfl rfl) :);
                                                                                    have q83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q74) q82 :); have q84 := (Tropic.Mag.joinOut _ _ _ _ q83
                                                                                    (@Tropic.Mag.forceOut q7 q20 _ _ q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q9 q10 _
                                                                                    (@Tropic.Mag.weak q7 q20 _ _ _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) (And.left q5)
                                                                                    (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q7 q20 _ 29 rfl rfl)) :);
                                                                                    have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q90) q95 :); (Tropic.Mag.finish _ _ q96 :) :);
                                                                                    have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q20 14 q17 29 rfl rfl) q97 :); have q125 := (fun
                                                                                    (q99 : Tropic.Cmp q7 q25 q4 q18) => have q113 := (fun (q110 : Tropic.Good q7 true false q18) => have q111 := (Tropic.Step.sign_zero _ _ q110 (@Iff.mp _ _
                                                                                    (@Tropic.Op.leSub q7 _ q11) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q99 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q111 :) :);
                                                                                    have q115 := (fun (q100 : ¬Tropic.Promo q7 true q18 q11) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q100 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q101
                                                                                    (Tropic.Pack.spot (Nat.pow 29 17)) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q18 _ (@Tropic.Lin.radd q7 q20 q18 _
                                                                                    (Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) q11 _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 17 _ 29 rfl rfl)
                                                                                    (@Tropic.Op.subRow q7 _ q11))) _ q108 :); (Tropic.Lin.finish q7 q20 true q18 false (Tropic.Pack.spot (Nat.pow 29 16))
                                                                                    (Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot
                                                                                    (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                                                    (Tropic.Pack.spot (Nat.pow 29 17)))) q109 0 (@Tropic.checked q7 q20 _ 29 rfl rfl) q113 :) :); have q116 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                    (Classical.byContradiction q115) :); have q117 := (Tropic.Step.cmp_link _ _ _ _ q99 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :);
                                                                                    have q118 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q116 q117 q26 :);
                                                                                    have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q25 q4 _ (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q18 _
                                                                                    (Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) q99 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q26) _ q118 :); have q120 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                                                    (Tropic.Mag.plus _ _ _ _ q27 _ q119) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q1 q10 _ q120 (@Tropic.checked q7 q20 _ 29 rfl rfl) :); have q122 := (Tropic.Mag.joinOut _ _ _ _
                                                                                    (Tropic.Mag.joinOut _ _ _ _ q121 q74) q82 :); have q123 := (Tropic.Mag.joinOut _ _ _ _ q122 (@Tropic.Mag.forceOut q7 q20 _ _ q8 _
                                                                                    (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q20 _ _ _ _
                                                                                    (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                    (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q7 q20 _ 29 rfl rfl)) :); have q124 := (Tropic.Mag.joinOut _ _ _ _
                                                                                    (Tropic.Mag.joinOut _ _ _ _ q123 q90) q95 :); (Tropic.Mag.finish _ _ q124 :) :); have q126 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                    (Tropic.spot_intro q7 q20 16 q18 29 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q98
                                                                                    (Tropic.Pack.spot (Nat.pow 29 16)) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q40) _ q127 :); have q132 := (fun
                                                                                    (q129 : Tropic.Cmp q7 q25 q4 (q4 - Slot.t s)) => have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q7 q20 q3 q3 _ _
                                                                                    (@Tropic.spot_intro q7 q20 18 _ 29 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@runs_slot z s))
                                                                                    (@Tropic.Step.cmp_link q7 q25 q4 _ q129 (Tropic.Step.cmp_z q7 q3 q4 q8 q1))) _ (@Tropic.Mag.weak q7 q20 q3 q25 q4 _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 18 _ 29 rfl rfl) q129 (Tropic.Step.cmp_z q7 q3 q4 q8 q1)
                                                                                    (@Tropic.Mag.twoMark q7 q3)) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q1 q10 _ q130 (@Tropic.checked q7 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                                                                    have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q20 18 _ 29 rfl rfl) q132 :); have q159 := (fun
                                                                                    (q134 : Tropic.Cmp q7 q25 q4 q19) => have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 _ q25 q4 _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q19 _ (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) q134 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q26) _ q152 :);
                                                                                    have q154 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q27 _ q153) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q1 q10 _ q154 (@Tropic.checked q7 q20 _ 29 rfl rfl) :);
                                                                                    have q156 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q74) q82 :); have q157 := (Tropic.Mag.joinOut _ _ _ _ q156
                                                                                    (@Tropic.Mag.forceOut q7 q20 _ _ q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q9 q10 _
                                                                                    (@Tropic.Mag.weak q7 q20 _ _ _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) (And.left q5)
                                                                                    (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q7 q20 _ 29 rfl rfl)) :);
                                                                                    have q158 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q157 q90) q95 :); (Tropic.Mag.finish _ _ q158 :) :);
                                                                                    have q160 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 19 q19 29 rfl rfl) q159 :); have q161 := (Tropic.Lin.times _ _ _ _
                                                                                    (Tropic.Pack.spot (Nat.pow 29 19)) q160 2 :); have q166 := (fun (q28 : ¬Tropic.Cmp q7 q25 q4 q16) => have q162 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                    (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) q28 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ q161 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 29 4))) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 18)) q133 _ q163 :); (Tropic.Lin.finish q7 q20 false q4 false
                                                                                    (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot
                                                                                    (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 29 15))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 21)) 1)
                                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                                                    (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 29 14))) (Tropic.Pack.spot (Nat.pow 29 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                    (Tropic.Pack.spot (Nat.pow 29 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))) (Tropic.Lin.plus _ _ _ _ _ q128 _ q164) 0
                                                                                    (@Tropic.checked q7 q20 _ 29 rfl rfl) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) (Classical.byContradiction q166)
                                                                                    (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q26 :); have q177 := (fun (q175 : Tropic.Good q7 true false q16) => Tropic.Step.cmp_link _ _ _ _
                                                                                    (Classical.byContradiction q166) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) (Tropic.Step.sign_zero _ _ q175 q52) :); have q179 := (fun
                                                                                    (q168 : ¬Tropic.Cmp q7 q25 q16 q11) => have q169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) q168 :);
                                                                                    have q170 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q16 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rzPlus q7 q20 _ q30 _ q32) _
                                                                                    (Tropic.Lin.rzPlus _ _ _ q36 _ q38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q169 :); (Tropic.Lin.finish q7 q20 true q16 false
                                                                                    (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 29 15)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot
                                                                                    (Nat.pow 29 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                    (Tropic.Pack.spot (Nat.pow 29 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                    (Nat.pow 29 19)) 2))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q174) 0 (@Tropic.checked q7 q20 _ 29 rfl rfl) q177 :) :); have q180 := (Tropic.Step.cmp_link _ _ _ _
                                                                                    (Classical.byContradiction q166) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 4 q16 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q11 29 rfl rfl) (Classical.byContradiction q179) q180 q26 :);
                                                                                    have q182 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q167 _ q181) :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                    (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q4 29 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q23 _ q182) q183 :);
                                                                                    have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q184 q74) q82 :); have q186 := (Tropic.Mag.joinOut _ _ _ _ q185
                                                                                    (@Tropic.Mag.forceOut q7 q20 _ _ q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q9 q10 _
                                                                                    (@Tropic.Mag.weak q7 q20 _ _ _ _ (@Tropic.spot_intro q7 q20 9 _ 29 rfl rfl) q8 _ (Tropic.spot_intro q7 q20 0 q8 29 rfl rfl) (And.left q5)
                                                                                    (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q7 q20 _ 29 rfl rfl)) :);
                                                                                    have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q90) q95 :); (Tropic.Mag.finish _ _ q187 :)
                                                                                  exact Classical.byContradiction q188))


include hp

lemma vol_gust {d : z.Pulse p} {h} (md : z.G.Mod h) (b : z.Beats d h) (a) :
    z.vol (z.gust d ◃ z.berth s a) (z.berth s a) =ₐ[z.G.v] h * s.mu := by
  rw [Slot.mu,show s.ell = hlog (s.b / s.a) by (suffices q0 : ∀ {s : Stamp}, Band.ell s.toBand = Real.log (s.b / s.a) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Slot.b s) (Slot.a s)
                                                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                     (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q6 :);
                                                     have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _ (fun i => (q2 i).b)
                                                     (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                     (Slot.a s) _ (fun i => (q2 i).a) q10 q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s / Slot.a s) _ (fun i => (q2 i).b / (q2 i).a)
                                                     (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.b s / Slot.a s)) _ q13 :);
                                                     have q15 := (Transfer.tr_eq _ _ (Slot.ell s) (hlog (Slot.b s / Slot.a s)) _ _ q7 q14 :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => @q0 (q2 q16)) :);
                                                     (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q18 :)
                                                   exact Transfer.doneClose _ _ q20); clear s hs vol_gust; intro s); rfl,←mul_assoc]
  refine z.integrate_shade hp s.a_pos s.lt.le ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toSettings
                                                      have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Scale.v (Params.d z)
                                                      let q7 := Tropic.Step.one q5
                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                      let q9 := Scale.v q2.r
                                                      have q10 := Tropic.Step.cmp_link q5 q9 q2.bar q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                      let q13 := Scale.v q2.G
                                                      let q16 := slotCap z
                                                      let q17 := floorWide z
                                                      let q18 := Scale.v q2.h
                                                      let q19 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q13 q16) q17) q6) q9) q18
                                                      have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q19)
                                                      have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                      have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                      let q23 := Tropic.Op.sub q5 (Slot.t s) q16
                                                      let q24 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h * Slot.t s) (Tropic.fork q5 2
                                                                                         (fun h_1 => h) fun h => Slot.t s)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q16) fun h => q16) (Tropic.fork q5 6 (fun h =>
                                                                                         q17) fun h => Tropic.Step.cost q5 q17))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q6) fun h => Tropic.Step.cost q5 q6)
                                                        (Tropic.fork q5 10 (fun h => q2.bar) fun h => q18)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q18) fun h => q13) (Tropic.fork q5 14 (fun h =>
                                                        Tropic.Step.cost q5 q13) fun h => q23))) }
                                                      have q26 := Tropic.spot_intro q5 q24 1 (h * Slot.t s) 13 rfl rfl
                                                      have q29 := Tropic.spot_intro q5 q24 4 (Tropic.Step.cost q5 q16) 13 rfl rfl
                                                      have q30 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                      let q31 := Scale.v q2.u
                                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q16 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                      let q33 := Tropic.Step.two q5
                                                      have q34 := Tropic.Mag.weak q5 q24 q19 q33 q16 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q5 q24 5 q16 13 rfl rfl) (Tropic.Step.cost q5 q16) (Tropic.Pack.spot
                                                        (Nat.pow 13 4)) q29 (Tropic.Step.cost_lb q5 q16) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q5 q19)
                                                      have q37 := @Iff.mp _ (Tropic.Good q5 true true q23) (Tropic.Op.leSub q5 (Slot.t s) q16) (And.right (@And.right _ _ hs))
                                                      have q38 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q5 q24 15 q23 13 rfl rfl) q37
                                                      have q42 := fun (q35 : ¬Tropic.Promo q5 true (Slot.t s) q16) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 5 q16 13 rfl rfl) q35 :);
                                                        have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q38 :);
                                                        have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q24 _ _ _ (@Tropic.Lin.radd q5 q24 q23 _ (@Tropic.spot_intro q5 q24 15 q23 13 rfl rfl) q16 _
                                                        (Tropic.spot_intro q5 q24 5 q16 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q5 _ q16))) _ q39 :);
                                                        (Tropic.Lin.finish q5 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q24 3 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q40 0 (@Tropic.checked q5 q24 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ _)
                                                        (@Slot.t_pos s)) :)
                                                      have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                      have q45 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                                                      have q47 := fun (q44 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q45 (Slot.t_pos s) (Tropic.Step.of_zero q5
                                                        (Slot.t s) true q44)
                                                      have q48 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q24 3 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 5 q16 13 rfl rfl) q43 q47 (Tropic.Mag.twoMark q5 q19)
                                                      have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q29 q30) _ (Tropic.Mag.plus _ _ _ _ q34 _ q48)
                                                      have q50 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                      have q52 := @Iff.mp _ (¬Tropic.Cmp q5 q16 q17 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                      have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl)
                                                      have q54 := Tropic.spot_intro q5 q24 7 (Tropic.Step.cost q5 q17) 13 rfl rfl
                                                      have q55 := Tropic.Mag.marked _ _ _ _ _ q54 (@Tropic.Mag.rightMark q5 q19 _ q17 q21)
                                                      have q56 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q17 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                      have q57 := Tropic.Mag.weak q5 q24 q19 q33 q17 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q24 6 q17 13 rfl rfl) (Tropic.Step.cost q5 q17) (Tropic.Pack.spot
                                                        (Nat.pow 13 7)) q54 (Tropic.Step.cost_lb q5 q17) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q5 q19)
                                                      have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q53) _ (Tropic.Mag.plus _ _ _ _ q55 _ q57)
                                                      have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 6 q17 13 rfl rfl) q52 q10 _ q58 (@Tropic.checked q5 q24 _ 13 rfl rfl)
                                                      have q60 := @Iff.mp _ (¬Tropic.Cmp q5 q17 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                      have q61 := Tropic.spot_intro q5 q24 9 (Tropic.Step.cost q5 q6) 13 rfl rfl
                                                      have q62 := Tropic.Mag.marked _ _ _ _ _ q61 (@Tropic.Mag.rightMark q5 q19 _ q6 (Tropic.Mag.leftMark _ _ _ _ q20))
                                                      have q63 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q6 q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                      have q64 := Tropic.Mag.weak q5 q24 q19 q33 q6 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q5 q24 8 q6 13 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 13 9)) q61
                                                        (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q5 q19)
                                                      have q65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q53) _ (Tropic.Mag.plus _ _ _ _ q62 _ q64)
                                                      have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q6 13 rfl rfl) q60 q10 _ q65 (@Tropic.checked q5 q24 _ 13 rfl rfl)
                                                      have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q5 q19 _ q18 (Tropic.Mag.rootMark q5 q19))
                                                      have q70 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q18 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q3))
                                                      have q71 := Tropic.spot_intro q5 q24 12 (Tropic.Step.cost q5 q18) 13 rfl rfl
                                                      have q72 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q24 11 q18 13 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q5 q19)
                                                      have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q53) _ (Tropic.Mag.plus _ _ _ _ q69 _ q72)
                                                      have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 11 q18 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                        (@And.right _ _ q3))) q10 _ q73 (@Tropic.checked q5 q24 _ 13 rfl rfl)
                                                      have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 14 _ 13 rfl rfl) q22
                                                      have q76 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q13 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q3))
                                                      have q77 := Tropic.spot_intro q5 q24 14 (Tropic.Step.cost q5 q13) 13 rfl rfl
                                                      have q78 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q24 13 q13 13 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q5 q19)
                                                      have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q53) _ (Tropic.Mag.plus _ _ _ _ q75 _ q78)
                                                      have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 13 q13 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@And.right _ _ q3))) q10 _ q79 (@Tropic.checked q5 q24 _ 13 rfl rfl)
                                                      have q82 := fun (q1 : ¬Scale.Mod q2.G (h * Slot.t s)) => have q15 := (fun (q11 : Tropic.Good q5 false false h) => have q12 := (Tropic.Step.prod_left q5 h (Slot.t s)
                                                        (h * Slot.t s) rfl q11 :); (Tropic.Step.cmp_z q5 q13 (h * Slot.t s) q7 q1 q12 :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 2 h 13 rfl rfl) _ _
                                                        (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) md q15 q22 :); have q27 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q24 2 h 13 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3
                                                        (Slot.t s) 13 rfl rfl) _ _ q26 rfl (Tropic.Step.cmp_z q5 q13 (h * Slot.t s) q7 q1) :); have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q27) _ q25 :);
                                                        have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ q26 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q28 _ q49) q50 :);
                                                        have q67 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q59) q66 :); have q68 := (Tropic.Mag.joinOut _ _ _ _ q67 (@Tropic.Mag.forceOut q5 q24 q19 q6 q7 _
                                                        (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 10 _ 13 rfl rfl) q8 q10 _ (@Tropic.Mag.weak q5 q24 q19 q9 _ _ (@Tropic.spot_intro q5 q24 10 _ 13 rfl rfl) q7 _
                                                        (Tropic.spot_intro q5 q24 0 q7 13 rfl rfl) (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 q19 _ q9 q20)) (@Tropic.checked q5 q24 _ 13 rfl rfl)) :);
                                                        have q81 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q74) q80 :); (Tropic.Mag.finish _ _ q81 :)
                                                      exact Classical.byContradiction q82)) _ (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) {d : Atlas.Chip (capture_3 p) → ℕ} {s : Stamp} (a : Gauge), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len (I := capture_4) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust d)) (Atlas.berth (capture_3 p) s a)) (Atlas.berth (capture_3 p) s a) i / (Atlas.Chip.cell i).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ capture.K)) (Nat.cast (Nat.card capture_4)) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                                      rename_i qi1
                                                                                                      let q4 := z.k
                                                                                                      let q11 := fixed ℝ
                                                                                                      let q19 := atlases z
                                                                                                      let q22 := z.L
                                                                                                      let q29 := chip z p
                                                                                                      let q51 := Arr q29 q11
                                                                                                      let q66 := parcel z p q22
                                                                                                      let q67 : (soil z p) := berth z s a
                                                                                                      let q68 := Wind.blow (gust z d) q67
                                                                                                      have q84 := @Rod.send._proof_1 qi1 z p q22 q22 (Wind.pen (gust z d)) q67
                                                                                                      let q104 : (Hy ℝ) := hnatCast z.n
                                                                                                      let q105 := hcard q22
                                                                                                      let q106 : (Hy ℝ) := hnatCast q105
                                                                                                      let q107 := NF.dg q4 * q106
                                                                                                      have q108 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q4) q106
                                                                                                      have q156 := fun (q1 : ShelfModel.Stage) => have q154 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) =>
                                                                                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                        have q152 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q150 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                                                                        (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q148 := (fun
                                                                                                        (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q11 _ z.bar _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q147 := (fun (q16 : Reidx q1)
                                                                                                        (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7 (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage
                                                                                                        (maps z) q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run i))
                                                                                                        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q23 (Rep.reidx q6 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                        (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q24 (Rep.reidx q8 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q25 (Rep.reidx q10 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ q17 q26 q18 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                                        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _
                                                                                                        (fun i => Atlas.Chip (q17 i (q5 (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q28 :); have q31 := (Transfer.Prog.models_push _
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q30 (@Transfer.tr_std q16.stage Type ℕ) :);
                                                                                                        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q145 := (fun (q20 : ShelfModel.Sample → Type)
                                                                                                        (q21 : Rep q16.stage q22 q20) => have q143 := (fun (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q33.run i)
                                                                                                        (q5 (q16.run (q33.run i)))) → ℕ) => let q36 := (q33.stage :); fun (q35 : Rep q36 d q34) => have q41 := (Transfer.Prog.models_push _
                                                                                                        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q33.run i))) (@Transfer.Prog.models_empty q36) (Rep.reidx
                                                                                                        (Rep.reidx q3 q16) q33) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
                                                                                                        (q33.run i))) q41 (Rep.reidx (Rep.reidx q6 q16) q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                                                                                        (fun i => q7 (q16.run (q33.run i))) q42 (Rep.reidx (Rep.reidx q8 q16) q33) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q33.run i))) q43 (Rep.reidx (Rep.reidx q10 q16) q33) :);
                                                                                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q17
                                                                                                        (q33.run i)) q44 (@Rep.reidx _ q19 _ _ q17 q18 q33) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                                                        (ρ.2 ρ.1.1.1.2)) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i =>
                                                                                                        Atlas.Chip (q17 (q33.run i) (q5 (q16.run (q33.run i))))) (@Transfer.Prog.models_empty q36) q46 :);
                                                                                                        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q47
                                                                                                        (@Transfer.tr_std q36 Type ℝ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q141 := (fun
                                                                                                        (q37 : ShelfModel.Sample → Stamp) (q38 : Rep q36 s q37) => have q139 := (fun (q39 : ShelfModel.Sample → Gauge) (q40 : Rep q36 a q39) =>
                                                                                                        have q132 := (fun (q50 : Obj.El q51) (q52 : Reidx q36) (q53 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q33.run (q52.run i)) (q5
                                                                                                        (q16.run (q33.run (q52.run i))))) → ℝ) (q54 : Rep q52.stage q50 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                                                                        (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q33.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx
                                                                                                        (Rep.reidx q3 q16) q33) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run
                                                                                                        (q33.run (q52.run i)))) q55 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q33) q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                                        (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q33.run (q52.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q33) q52) :);
                                                                                                        have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q33) q52 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
                                                                                                        (fun i => q9 (q16.run (q33.run (q52.run i)))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q17 (q33.run (q52.run i))) q59 (@Rep.reidx q36 q19 _ _ _
                                                                                                        (@Rep.reidx _ q19 _ _ q17 q18 q33) q52) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q60 :);
                                                                                                        have q130 : (∀ (q62 : Obj.El q29) (q63 : Reidx q52.stage) (q64 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q16.run (q33.run
                                                                                                          (q52.run (q63.run i))))) (p := q5 (q16.run (q33.run (q52.run (q63.run i))))) (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run
                                                                                                          (q33.run (q52.run (q63.run i))))))), Rep q63.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q16.run (q33.run
                                                                                                          (q52.run (q63.run i))))) (p := q5 (q16.run (q33.run (q52.run (q63.run i))))) (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run
                                                                                                          (q33.run (q52.run (q63.run i))))))) q62 q64 → Transfer.Tr q63.stage (density z q68 q67 q62 = ieval q50 q62) fun
                                                                                                          (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) ()
                                                                                                          (Atlas.len (I := q20 (q33.run (q52.run (q63.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i)))))
                                                                                                          (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39
                                                                                                          (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37
                                                                                                          (q52.run (q63.run i))) (q39 (q52.run (q63.run i)))) (q64 i) / (Atlas.Chip.cell (q64 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast
                                                                                                          (Module.finrank ℚ (q2 (q16.run (q33.run (q52.run (q63.run i))))).K)) (Nat.cast (Nat.card (q20 (q33.run (q52.run
                                                                                                          (q63.run i)))))) * Nat.cast (q7 (q16.run (q33.run (q52.run (q63.run i))))) * Nat.cast (q7 (q16.run (q33.run (q52.run
                                                                                                          (q63.run i))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q20
                                                                                                          (q33.run (q52.run (q63.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run
                                                                                                          (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i)))))
                                                                                                          (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39
                                                                                                          (q52.run (q63.run i)))) (q64 i) / (Atlas.Chip.cell (q64 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run
                                                                                                          (q52.run (q63.run i))))).K)) (Nat.cast (Nat.card (q20 (q33.run (q52.run (q63.run i)))))) * Nat.cast (q7 (q16.run (q33.run (q52.run
                                                                                                          (q63.run i))))) * Nat.cast (q7 (q16.run (q33.run (q52.run (q63.run i))))))).2 = (Sigma.mk (β := fun
                                                                                                          (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) =>
                                                                                                          Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
                                                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst
                                                                                                          (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))
                                                                                                          (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q16.run
                                                                                                          (q33.run (q52.run (q63.run i))))) (p := q5 (q16.run (q33.run (q52.run (q63.run i))))) (q17 (q33.run (q52.run (q63.run i))) (q5
                                                                                                          (q16.run (q33.run (q52.run (q63.run i)))))))) ℝ) (q53 (q63.run i))) (q64 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst
                                                                                                          (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                          Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                          (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                          (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                                          Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
                                                                                                          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                                          (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type))
                                                                                                          (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                                          (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk
                                                                                                          (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q16.run (q33.run (q52.run (q63.run i))))) (p := q5 (q16.run (q33.run (q52.run
                                                                                                          (q63.run i))))) (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))))) ℝ) (q53 (q63.run i)))
                                                                                                          (q64 i)).2) := (fun (q62 : Obj.El q29) (q63 : Reidx q52.stage) (q64 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q33.run (q52.run
                                                                                                        (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i))))))) (q65 : Rep q63.stage q62 q64) =>
                                                                                                        have q69 := (@density._proof_1 qi1 z p q22 q68 q67 q62 :); let q70 := (Transfer.Prog.read
                                                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ =>
                                                                                                        Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                                        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29
                                                                                                        (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q66 (Transfer.Prog.push
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q66 (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q68) q67) q62) q11 q69 :);
                                                                                                        let q71 := (q70 / Cell.freq q62 :); have q72 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q71 (area z) :);
                                                                                                        have q73 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q70 (Cell.freq q62) :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                                                        (Rep.reidx q8 q16) q33) q52) q63 :); have q75 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q33) q52) q63 :);
                                                                                                        have q76 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q33) q52) q63 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q33.run (q52.run (q63.run i)))))
                                                                                                        (@Transfer.Prog.models_empty q63.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                                                                                                        q5 (q16.run (q33.run (q52.run (q63.run i))))) q77 q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                                                                                        (fun i => q7 (q16.run (q33.run (q52.run (q63.run i))))) q78 q74 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
                                                                                                        (fun i => q9 (q16.run (q33.run (q52.run (q63.run i))))) q79 (Rep.reidx q58 q63) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q17 (q33.run (q52.run (q63.run i)))) q80
                                                                                                        (@Rep.reidx _ q19 _ _ _ (@Rep.reidx q36 q19 _ _ _ (@Rep.reidx _ q19 _ _ q17 q18 q33) q52) q63) :); have q82 := (Rep.reidx (Rep.reidx
                                                                                                        (Rep.reidx q21 q33) q52) q63 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i =>
                                                                                                        q20 (q33.run (q52.run (q63.run i)))) q81 q82 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p d) _
                                                                                                        (@Transfer.Prog.models_push _ _ _ _ _ d _ _ q81 (@Rep.reidx _ _ _ d _ (@Rep.reidx q36 _ _ d q34 q35 q52) q63)) :);
                                                                                                        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q33.run (q52.run
                                                                                                        (q63.run i)))) q81 q82 :); have q87 := (@Transfer.Prog.models_push q63.stage
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) (gust z d) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))⟩, q5 (q16.run (q33.run (q52.run (q63.run i))))⟩, q7 (q16.run (q33.run (q52.run (q63.run i))))⟩, q9 (q16.run
                                                                                                        (q33.run (q52.run (q63.run i))))⟩, q17 (q33.run (q52.run (q63.run i)))⟩, q20 (q33.run (q52.run (q63.run i)))⟩) (fun i => Atlas.gust (q34
                                                                                                        (q52.run (q63.run i)))) q86 q85 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p (gust z d)) _ q87 :);
                                                                                                        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q33.run (q52.run
                                                                                                        (q63.run i)))) q83 q82 :); have q90 := (@Transfer.Prog.models_push q63.stage
                                                                                                        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                                        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q22 q22) (Transfer.Prog.push
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q22) (Wind.pen (gust z d)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
                                                                                                        (q16.run (q33.run (q52.run (q63.run i))))⟩, q5 (q16.run (q33.run (q52.run (q63.run i))))⟩, q7 (q16.run (q33.run (q52.run
                                                                                                        (q63.run i))))⟩, q9 (q16.run (q33.run (q52.run (q63.run i))))⟩, q17 (q33.run (q52.run (q63.run i)))⟩, q20 (q33.run (q52.run
                                                                                                        (q63.run i)))⟩, q20 (q33.run (q52.run (q63.run i)))⟩) (fun i => Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))) q89 q88 :);
                                                                                                        have q91 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q37 (q52.run (q63.run i))) q86 (Rep.reidx
                                                                                                        (Rep.reidx q38 q52) q63) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ a _ (fun i => q39 (q52.run
                                                                                                        (q63.run i))) q91 (Rep.reidx (Rep.reidx q40 q52) q63) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (@berth._proof_1 qi1 z p s a) _ q92 :); have q94 := (@Transfer.Prog.models_push q63.stage
                                                                                                        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                                        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q66 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                                        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q22 q22) (Transfer.Prog.push
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q22) (Wind.pen (gust z d))) q67 (fun i =>
                                                                                                        ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q33.run (q52.run (q63.run i))))⟩, q5 (q16.run (q33.run (q52.run (q63.run i))))⟩, q7 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))⟩, q9 (q16.run (q33.run (q52.run (q63.run i))))⟩, q17 (q33.run (q52.run (q63.run i)))⟩, q20 (q33.run (q52.run
                                                                                                        (q63.run i)))⟩, q20 (q33.run (q52.run (q63.run i)))⟩, Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))⟩) (fun i => Atlas.berth
                                                                                                        (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run
                                                                                                        (q63.run i)))) q90 q93 :); have q95 := (@Transfer.Prog.models_push q63.stage
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q66 (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q68 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q33.run (q52.run
                                                                                                        (q63.run i))))⟩, q5 (q16.run (q33.run (q52.run (q63.run i))))⟩, q7 (q16.run (q33.run (q52.run (q63.run i))))⟩, q9 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))⟩, q17 (q33.run (q52.run (q63.run i)))⟩, q20 (q33.run (q52.run (q63.run i)))⟩) (fun i => Atlas.Rod.send
                                                                                                        (Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i))))) q83 (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q94) :);
                                                                                                        have q96 := (@Transfer.Prog.models_push q63.stage
                                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q66 (Transfer.Prog.push
                                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                                                                        (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q66 (Transfer.Prog.push
                                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
                                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
                                                                                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push
                                                                                                        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
                                                                                                        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q68) q67 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))⟩, q5 (q16.run (q33.run (q52.run (q63.run i))))⟩, q7 (q16.run (q33.run (q52.run (q63.run i))))⟩, q9 (q16.run
                                                                                                        (q33.run (q52.run (q63.run i))))⟩, q17 (q33.run (q52.run (q63.run i)))⟩, q20 (q33.run (q52.run (q63.run i)))⟩, Atlas.Rod.send
                                                                                                        (Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i))))⟩) (fun i => Atlas.berth (q17 (q33.run (q52.run
                                                                                                        (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i)))) q95 q93 :);
                                                                                                        have q97 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ q62 _ q64 q96 q65 :);
                                                                                                        have q98 := (@Transfer.Prog.models_empty q63.stage :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q97 :);
                                                                                                        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q70 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20 (q33.run (q52.run
                                                                                                        (q63.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q34 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run
                                                                                                        (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i))))) (Atlas.berth
                                                                                                        (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run
                                                                                                        (q63.run i)))) (q64 i)) q98 q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q62) _
                                                                                                        (@Transfer.Prog.models_push _ _ _ q29 _ q62 _ q64 q81 q65) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
                                                                                                        (Cell.freq q62) _ (fun i => (Atlas.Chip.cell (q64 i)).b) q100 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q11 _ q71 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20 (q33.run (q52.run (q63.run i)))) (Atlas.Rod.send (Atlas.Wind.pen
                                                                                                        (Atlas.gust (q34 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5 (q16.run (q33.run (q52.run
                                                                                                        (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i))))) (Atlas.berth (q17 (q33.run (q52.run (q63.run i))) (q5
                                                                                                        (q16.run (q33.run (q52.run (q63.run i)))))) (q37 (q52.run (q63.run i))) (q39 (q52.run (q63.run i)))) (q64 i) / (Atlas.Chip.cell
                                                                                                        (q64 i)).b) (@Transfer.Prog.models_empty q63.stage) (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q102) :);
                                                                                                        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ q98 q76) :);
                                                                                                        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (NF.dg q4) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))).K)) q98 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _
                                                                                                        (fun i => q20 (q33.run (q52.run (q63.run i)))) q98 q82 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (hcard._proof_1 q22) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q105 _ (fun i => Nat.card (q20
                                                                                                        (q33.run (q52.run (q63.run i))))) q98 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (@hnatCast._proof_1 ℝ Real.instNatCast q105) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q106 _ (fun i =>
                                                                                                        Nat.cast (Nat.card (q20 (q33.run (q52.run (q63.run i)))))) q110 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q11 _ q107 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run (q52.run (q63.run i))))).K) * Nat.cast (Nat.card (q20
                                                                                                        (q33.run (q52.run (q63.run i)))))) q98 (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q115) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q98 q74) :);
                                                                                                        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q104 _ (fun i => Nat.cast (q7 (q16.run (q33.run (q52.run
                                                                                                        (q63.run i)))))) q116 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q107 q104) _ q118 :);
                                                                                                        have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run
                                                                                                        (q52.run (q63.run i))))).K) * Nat.cast (Nat.card (q20 (q33.run (q52.run (q63.run i))))) * Nat.cast (q7 (q16.run (q33.run (q52.run
                                                                                                        (q63.run i)))))) q98 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q104 _ (fun i => Nat.cast (q7 (q16.run
                                                                                                        (q33.run (q52.run (q63.run i)))))) q120 q117 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul
                                                                                                        (ent z) q104) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ
                                                                                                        (q2 (q16.run (q33.run (q52.run (q63.run i))))).K) * Nat.cast (Nat.card (q20 (q33.run (q52.run (q63.run i))))) * Nat.cast (q7 (q16.run
                                                                                                        (q33.run (q52.run (q63.run i))))) * Nat.cast (q7 (q16.run (q33.run (q52.run (q63.run i)))))) q103 q122 :);
                                                                                                        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q29 _ (fun i => Atlas.Chip (q17 (q33.run (q52.run
                                                                                                        (q63.run i))) (q5 (q16.run (q33.run (q52.run (q63.run i))))))) q98 (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :);
                                                                                                        have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q124
                                                                                                        (@Transfer.tr_std q63.stage Type ℝ) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q51 _ q50 _ (fun i => q53
                                                                                                        (q63.run i)) q125 (Rep.reidx q54 q63) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ q62 _ q64 q126 q65 :);
                                                                                                        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q11 q50 q62) _ q127 :); (Transfer.tr_eq _ _ (density z q68 q67 q62)
                                                                                                        (ieval q50 q62) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q123) q128 :) :); (@Transfer.tr_all q52.stage q29 (fun i => Atlas.Chip (q17
                                                                                                        (q33.run (q52.run i)) (q5 (q16.run (q33.run (q52.run i)))))) (fun i => density z q68 q67 i = ieval q50 i) (fun (i : ShelfModel.Sample)
                                                                                                        (i_1 : Atlas.Chip (k₀ := q2 (q16.run (q33.run (q52.run i)))) (p := q5 (q16.run (q33.run (q52.run i)))) (q17 (q33.run (q52.run i)) (q5
                                                                                                        (q16.run (q33.run (q52.run i)))))) => Atlas.len (I := q20 (q33.run (q52.run i))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q34
                                                                                                        (q52.run i)))) (Atlas.berth (q17 (q33.run (q52.run i)) (q5 (q16.run (q33.run (q52.run i))))) (q37 (q52.run i)) (q39 (q52.run i))))
                                                                                                        (Atlas.berth (q17 (q33.run (q52.run i)) (q5 (q16.run (q33.run (q52.run i))))) (q37 (q52.run i)) (q39
                                                                                                        (q52.run i))) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run (q52.run i)))).K))
                                                                                                        (Nat.cast (Nat.card (q20 (q33.run (q52.run i))))) * Nat.cast (q7 (q16.run (q33.run (q52.run i)))) * Nat.cast (q7 (q16.run (q33.run
                                                                                                        (q52.run i))))) = q53 i i_1) q61 q130 :) :); have q133 := (Transfer.tr_ex q51 _ (fun f' =>
                                                                                                        ∀ (i : Obj.El q29), density z q68 q67 i = ieval f' i) (fun (i : ShelfModel.Sample) (f' : Atlas.Chip (k₀ := q2 (q16.run (q33.run i)))
                                                                                                        (p := q5 (q16.run (q33.run i))) (q17 (q33.run i) (q5 (q16.run (q33.run i)))) → ℝ) => ∀ (i_1 : Atlas.Chip (k₀ := q2 (q16.run
                                                                                                        (q33.run i))) (p := q5 (q16.run (q33.run i))) (q17 (q33.run i) (q5 (q16.run (q33.run i))))), Atlas.len (I := q20 (q33.run i))
                                                                                                        (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q34 i))) (Atlas.berth (q17 (q33.run i) (q5 (q16.run (q33.run i)))) (q37 i) (q39 i)))
                                                                                                        (Atlas.berth (q17 (q33.run i) (q5 (q16.run (q33.run i)))) (q37 i) (q39 i)) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                                                                        (Module.finrank ℚ (q2 (q16.run (q33.run i))).K)) (Nat.cast (Nat.card (q20 (q33.run i)))) * Nat.cast (q7 (q16.run
                                                                                                        (q33.run i))) * Nat.cast (q7 (q16.run (q33.run i)))) = f' i_1) q49 q132 :);
                                                                                                        have q137 : (∀ (q134 : ShelfModel.Sample), ∃ (f' : Atlas.Chip (k₀ := q2 (q16.run (q33.run q134))) (p := q5 (q16.run (q33.run q134)))
                                                                                                          (q17 (q33.run q134) (q5 (q16.run (q33.run q134)))) → ℝ), ∀ (i : Atlas.Chip (k₀ := q2 (q16.run (q33.run q134))) (p := q5 (q16.run
                                                                                                          (q33.run q134))) (q17 (q33.run q134) (q5 (q16.run (q33.run q134))))), Atlas.len (I := q20 (q33.run q134)) (Atlas.Rod.send
                                                                                                          (Atlas.Wind.pen (Atlas.gust (q34 q134))) (Atlas.berth (q17 (q33.run q134) (q5 (q16.run (q33.run q134)))) (q37 q134) (q39 q134)))
                                                                                                          (Atlas.berth (q17 (q33.run q134) (q5 (q16.run (q33.run q134)))) (q37 q134) (q39 q134)) i / (Atlas.Chip.cell i).b / (HMul.hMul (α := ℝ)
                                                                                                          (Nat.cast (Module.finrank ℚ (q2 (q16.run (q33.run q134))).K)) (Nat.cast (Nat.card (q20 (q33.run q134)))) * Nat.cast (q7 (q16.run
                                                                                                          (q33.run q134))) * Nat.cast (q7 (q16.run (q33.run q134)))) = f' i) := (fun (q134 : ShelfModel.Sample) => let q135 := (q16.run
                                                                                                        (q33.run q134) :); (@q0 (q2 q135) (q5 q135) (q7 q135) (q9 q135) (q17 (q33.run q134)) (q20 (q33.run q134)) (q34 q134) (q37 q134)
                                                                                                        (q39 q134) :) :); have q138 := (Transfer.finish (Native (density z q68 q67)) _ q133 q137 :); (Transfer.doneBase q36 _ q138 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 Type Gauge) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                        (@Transfer.tr_std q36 Type Stamp) q141 :) :); (@Transfer.discharge.{0} q16.stage (Transfer.charge
                                                                                                        (Transfer.charge ShelfModel.Stage.first (fixed Gauge) a) (fixed Stamp) s) (Native (density z q68 q67)) (Pulse z p) d (fun i =>
                                                                                                        Atlas.Chip (q17 i (q5 (q16.run i))) → ℕ) q32 q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage
                                                                                                        (Type 1) Type) q145 :) :); (Transfer.discharge _ _ q19 _ _ q15 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                                        (@Transfer.tr_std q1 Type ℝ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q150 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q152 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q154 :)
                                                                                                      exact Transfer.doneClose _ _ q156); clear p s hp hs vol_gust d b a; intro capture p capture capture capture capture d s a); exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · exact s.b_le.trans (by rw [mul_comm]; gcongr <;> (first
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                         have q4 := Tropic.Step.inv_good q3 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                         have q6 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I s))
                                                         have q8 := fun (q5 : ¬Tropic.Good q3 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q3 true true (HB.a (Slot.I s))) q6 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                           (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q5))
                                                         have q9 := fun (q1 : ¬0 ≤ Slot.a s) => q1 (Iff.mp q4 (Classical.byContradiction q8))
                                                         exact Classical.byContradiction q9)
                                                      | (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         have q4 := Tropic.Op.leSub ({ K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) 2 (HPrime.num p)
                                                         have q5 := @Iff.mpr _ (Tropic.Good { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true
                                                           (Tropic.Op.sub { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 2 (HPrime.num p))) q4 (@Iff.mp _ _ q4 (@HPrime.num_two_le p))
                                                         exact Classical.byContradiction (fun (q1 : ¬2 ≤ HPrime.num p) => q1 q5))))
  · intro c hc; exact z.density_gust hs md b a c (Cell.fog_lit.mp hc)
  · intro c hc
    rw [←z.delta_eq (z.gust_le ..),delta_gust,
      Cell.panes_off (Cell.fog_lit.not.mp hc),runs_zero,mul_zero]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
     have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 0 (0 - 0) 5 rfl rfl
     have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 1 (Tropic.Step.zero q3) 5 rfl rfl
     have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
     let q9 := Tropic.Step.one q3
     have q11 := And.right (And.right (Settings.gaps z.toSettings))
     have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d z)) z.bar q9) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
     have q13 := Tropic.Step.cmp_link q3 (Scale.v z.r) z.bar q9 (And.left (And.right q11)) (Tropic.Step.cmp_z _ _ _ _ q12)
     have q16 := fun (q1 : ¬AlmostEq (Scale.v z.G) 0 0) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (Scale.v z.G) q9 (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q14 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q10) q13 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q7) 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
     exact Classical.byContradiction q16)

lemma debt_ballast {e} (md : z.G.Mod (z.load e)) (a) :
    z.debt (z.ballast e ◃ z.berth (p := p) s a) (z.berth s a) =ₐ[z.G.v] z.fare p e * s.nu := by
  rw [Slot.nu, ←mul_assoc,debt_eval]
  refine z.altitude_total hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toSettings
                                     let q3 := fare z p e * Slot.t s
                                     have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                     let q7 := Tropic.Step.one q6
                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                     have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                     let q10 := Scale.v q2.G
                                     let q11 := Scale.v q2.u
                                     let q12 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q10 q11) (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r))
                                       (Scale.v q2.h)
                                     let q13 := hintCast e * HPrime.log p
                                     let q14 : (Hy ℝ) := hnatCast q2.n
                                     have q15 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 0 q7 25 rfl rfl
                                     have q16 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q15)
                                     have q20 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 2 (hintCast e) 25 rfl rfl
                                     have q21 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 3 (HPrime.log p) 25 rfl rfl
                                     have q22 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 4 q13 25 rfl rfl
                                     have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) q14 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                     have q35 := fun (q32 : Tropic.Good q6 false false (Tropic.Op.inv q6 q14)) => have q34 := (Iff.mp (@Tropic.Step.inv_good q6 q14 _ rfl _ _) q32 :); (Tropic.Step.cmp_z _ _ _ _ q33 q34 :)
                                     have q41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q12 _ _ (@Tropic.Mag.leftMark q6 q12 _ _ (@Tropic.Mag.rootMark q6 q12)))
                                     have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                     have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                     let q49 := Tropic.Step.two q6
                                     have q50 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 10 (slotCap z) 25 rfl rfl
                                     have q51 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 9 (Tropic.Step.cost q6 (slotCap z)) 25 rfl rfl
                                     have q52 := Tropic.Mag.weak _ _ _ q49 _ _ q50 _ _ q51 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q6 q12)
                                     have q54 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 20 (Tropic.Op.sub q6 (Slot.t s) (slotCap z)) 25 rfl rfl
                                     have q55 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) (slotCap z))) (Tropic.Op.leSub q6 (Slot.t s) (slotCap z)) (And.right (@And.right _ _ hs))
                                     have q59 := fun (q53 : ¬Tropic.Promo q6 true (Slot.t s) (slotCap z)) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
                                       (@Tropic.Lin.ofNotPromo q6 _ _ _ _ _ q50 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q54 q55) :); have q57 := (Tropic.Lin.plus _ _ _ _ _
                                       (@Tropic.Lin.ofZero q6 _ _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 20 _ 25 rfl rfl) _ _ q50 _ _ (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q56 :);
                                       (Tropic.Lin.finish q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e) (Tropic.fork q6 3
                                                                  (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7 (fun h => Slot.t s)
                                                                  (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => slotCap z)
                                          fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z))))) (Tropic.fork q6 17
                                          (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10) (Tropic.fork q6 19 (fun h =>
                                          Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 7)) (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))))) q57 0 (@Tropic.checked q6 _ _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos s)) :)
                                     have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                     have q62 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                     have q64 := fun (q61 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q62 (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q61)
                                     have q65 := Tropic.Mag.weak _ _ _ q49 _ _ (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) _ _ q50 q60 q64 (Tropic.Mag.twoMark q6 q12)
                                     have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q12 _ _ (@Tropic.spot_intro q6 _ 9 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q12 _ _ (Tropic.Mag.leftMark _ _ _ _ q41))) _
                                       (Tropic.Mag.plus _ _ _ _ q52 _ q65)
                                     have q69 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 1 q3 25 rfl rfl
                                     have q70 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                        (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                        (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10
                                       (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))
                                       (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10) (Tropic.fork q6 19
                                       (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
                                       (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
                                       (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 25 7))))))))) 25 rfl rfl
                                     have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (Tropic.Mag.ofOne _ _ _ q15)) _ (@Tropic.Mag.plus q6 _ q12 _ (@Tropic.Mag.marked q6 _ q12 _ _ q51 (@Tropic.Mag.rightMark q6 q12 _ _
                                       (Tropic.Mag.leftMark _ _ _ _ q41))) _ q52)
                                     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q50 q48 q9 _ q72 (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q74 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                     have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                     have q76 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 11 (floorWide z) 25 rfl rfl
                                     have q77 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 12 (Tropic.Step.cost q6 (floorWide z)) 25 rfl rfl
                                     have q78 := Tropic.Mag.weak _ _ _ q49 _ _ q76 _ _ q77 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q12)
                                     have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q12 _ _ (@Tropic.spot_intro q6 _ 12 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q12 _ _ q41)) _ q78
                                     have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (Tropic.Mag.ofOne _ _ _ q15)) _ q79
                                     have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 _ 11 _ 25 rfl rfl) q74 q9 _ q80 (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q83 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                     have q84 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q12 _ _ (@Tropic.Mag.leftMark q6 q12 _ _ (@Tropic.Mag.rootMark q6 q12)))
                                     have q85 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 14 (Tropic.Step.cost q6 (Scale.v (d z))) 25 rfl rfl
                                     have q86 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                     have q87 := Tropic.Mag.weak _ _ _ q49 _ _ (@Tropic.spot_intro q6 _ 13 _ 25 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q6 q12)
                                     have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q85 q84) _ q87
                                     have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (Tropic.Mag.ofOne _ _ _ q15)) _ q88
                                     have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 _ 13 _ 25 rfl rfl) q83 q9 _ q89 (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q91 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 15 _ 25 rfl rfl) _ _ q15 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 q12 _ _ (@Tropic.Mag.leftMark q6 q12 _ _
                                       (@Tropic.Mag.rootMark q6 q12)))
                                     have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 _ 15 _ 25 rfl rfl) q8 q9 _ q91 (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q94 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                     have q95 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 16 (Scale.v q2.h) 25 rfl rfl
                                     have q96 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                           (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                           (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 17 (Tropic.Step.cost q6 (Scale.v q2.h)) 25 rfl rfl
                                     have q97 := Tropic.Mag.weak _ _ _ q49 _ _ q95 _ _ q96 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q6 q12)
                                     have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q12 _ _ (@Tropic.spot_intro q6 _ 17 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q12 _ _ (@Tropic.Mag.rootMark q6 q12))) _ q97
                                     have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (Tropic.Mag.ofOne _ _ _ q15)) _ q98
                                     have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 _ 16 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q99 (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q101 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q10 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                     have q102 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                            (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                            (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 18 q10 25 rfl rfl
                                     have q103 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hintCast e)
                                                                            (Tropic.fork q6 3 (fun h => HPrime.log p) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.inv q6 q14) fun h => q13 / q14) (Tropic.fork q6 7
                                                                            (fun h => Slot.t s) (Tropic.fork q6 8 (fun h => hintCast e / q14) fun h => Tropic.Step.cost q6 (slotCap z))))) (Tropic.fork q6 14 (Tropic.fork q6 11
                                       (Tropic.fork q6 10 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6
                                       (Scale.v (d z))))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q2.bar) (Tropic.fork q6 16 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 18 (fun h => q10)
                                       (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q10) fun h => Tropic.Op.sub q6 (Slot.t s) (slotCap z))))) }) 19 (Tropic.Step.cost q6 q10) 25 rfl rfl
                                     have q104 := Tropic.Mag.weak _ _ _ q49 _ _ q102 _ _ q103 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q101) (Tropic.Mag.twoMark q6 q12)
                                     have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q12 q10 _ (@Tropic.spot_intro q6 _ 19 _ 25 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q42)) _ q104
                                     have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (Tropic.Mag.ofOne _ _ _ q15)) _ q105
                                     have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 _ 18 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q106
                                       (@Tropic.checked q6 _ _ 25 rfl rfl)
                                     have q109 := fun (q1 : ¬Scale.Mod q2.G q3) => have q19 := (fun (q17 : Tropic.Good q6 false false q13) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Tropic.Step.prod_left q6 _ _ q3 rfl
                                       (@Tropic.Step.prod_left q6 q13 _ _ (@Tropic.Op.divRow q6 q13 q14) q17)) :); have q23 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _ q21 _ _ q22 (@Eq.refl (Obj.El (fixed ℝ)) q13) q19 :);
                                       have q24 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q16) _ (Tropic.Mag.ofUnit _ _ q12 _ q23) :); have q27 := (fun (q25 : Tropic.Good q6 false false (q13 / q14)) =>
                                       Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Tropic.Step.prod_left q6 _ _ q3 rfl q25) :); have q28 := (Tropic.Mag.ofMul _ _ _ _ q22 _ _ (@Tropic.spot_intro q6 _ 5 _ 25 rfl rfl) _ _
                                       (@Tropic.spot_intro q6 _ 6 _ 25 rfl rfl) (Tropic.Op.divRow q6 q13 q14) q27 :); have q31 := (fun (q29 : Tropic.Good q6 false false (hintCast e)) => Tropic.Step.cmp_z q6 q10 q3 q7 q1
                                       (@Tropic.Step.prod_left q6 _ _ q3 rfl (@Tropic.Step.prod_left q6 q13 _ _ (Tropic.Op.divRow q6 q13 q14) (@Tropic.Step.prod_left q6 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q13) q29))) :);
                                       have q36 := (Tropic.Step.prod_nz q6 (hintCast e) (Tropic.Op.inv q6 q14) (hintCast e / q14) (Tropic.Op.divRow q6 (hintCast e) q14) q31 q35 :); have q37 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _
                                       (@Tropic.spot_intro q6 _ 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl) (Tropic.Op.divRow q6 (hintCast e) q14) q36 :); have q38 := (Tropic.Mag.ofUnit _ _ q12 _
                                       (Tropic.Mag.negUnit _ _ _ q37) :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q12 _ (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 25 rfl rfl) _ _
                                       (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 25 rfl rfl) rfl (@Tropic.Step.cmp_z q6 q10 q3 q7 q1))) _ q38 :); have q40 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.ofUnit _ _ q12 _ q28) _ q39 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl) _ _ q15 md q36 (Tropic.Mag.leftMark _ _ _ _ q42) :); have q46 := (fun
                                       (q44 : Tropic.Good q6 false false (HPrime.log p)) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Tropic.Step.prod_left q6 _ _ q3 rfl (@Tropic.Step.prod_left q6 q13 _ _ (Tropic.Op.divRow q6 q13 q14)
                                       (@Tropic.Step.prod_right q6 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q13) q44))) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q15 (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) q46
                                       (Tropic.Mag.rightMark _ _ _ _ q42) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q47) _ q66 :); have q68 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.plus _ _ _ _ q24 _ q40) _ q67 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q69 q1 q9 _ q68 q70 :); have q82 := (Tropic.Mag.joinOut _ _ _ _
                                       (Tropic.Mag.joinOut _ _ _ _ q71 q73) q81 :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q90) q92 :); have q108 := (Tropic.Mag.joinOut _ _ _ _
                                       (Tropic.Mag.joinOut _ _ _ _ q93 q100) q107 :); (Tropic.Mag.finish _ _ q108 :)
                                     exact Classical.byContradiction q109)) _ (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) {e : ℤ} {s : Stamp} (a : Gauge), ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.len (I := capture_4) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast e)) (Atlas.berth (capture_3 p) s a)) (Atlas.berth (capture_3 p) s a) i / (Atlas.Chip.cell i).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ capture.K)) (Nat.cast (Nat.card capture_4)) * Nat.cast capture_1 * Nat.cast capture_1) - Atlas.len (I := capture_4) (Atlas.berth (capture_3 p) s a) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast e)) (Atlas.berth (capture_3 p) s a)) i / (Atlas.Chip.cell i).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ capture.K)) (Nat.cast (Nat.card capture_4)) * Nat.cast capture_1 * Nat.cast capture_1) = f' i from (by
                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                      rename_i qi1
                                                                                      let q4 := z.k
                                                                                      let q11 := fixed ℝ
                                                                                      let q22 := z.L
                                                                                      let q35 := chip z p
                                                                                      let q40 := Arr q35 q11
                                                                                      let q54 : (Wind z p) := ballast z e
                                                                                      let q55 : (soil z p) := berth z s a
                                                                                      let q56 := Wind.blow q54 q55
                                                                                      let q59 := parcel z p q22
                                                                                      let q60 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
                                                                                        ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22
                                                                                      have q73 := @Rod.send._proof_1 qi1 z p q22 q22 (Wind.pen q54) q55
                                                                                      let q93 : (Hy ℝ) := hnatCast z.n
                                                                                      let q94 := hcard q22
                                                                                      let q95 : (Hy ℝ) := hnatCast q94
                                                                                      let q96 := NF.dg q4 * q95
                                                                                      have q97 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q4) q95
                                                                                      have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) =>
                                                                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                        have q156 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q154 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) =>
                                                                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q152 := (fun (q9 : ShelfModel.Sample → ℝ)
                                                                                        (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _
                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q150 := (fun (q16 : Reidx q1)
                                                                                        (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7 (q16.run i)) (q9 (q16.run i))) => let q19 := (q16.stage :); fun
                                                                                        (q18 : Rep q19 (maps z) q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run i))
                                                                                        (@Transfer.Prog.models_empty q19) (Rep.reidx q3 q16) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5
                                                                                        (q16.run i)) q29 (Rep.reidx q6 q16) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q30
                                                                                        (Rep.reidx q8 q16) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q31 (Rep.reidx q10 q16) :);
                                                                                        have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q17 q32 q18 :);
                                                                                        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) _ q35 _ (fun i => Atlas.Chip (q17 i (q5 (q16.run i)))) (@Transfer.Prog.models_empty q19) q34 :);
                                                                                        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q36 (@Transfer.tr_std q19 Type ℝ) :);
                                                                                        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q148 := (fun (q20 : ShelfModel.Sample → Type)
                                                                                        (q21 : Rep q19 q22 q20) => have q146 := (fun (q23 : ShelfModel.Sample → ℤ) (q24 : Rep q19 e q23) => have q144 := (fun (q25 : ShelfModel.Sample → Stamp)
                                                                                        (q26 : Rep q19 s q25) => have q142 := (fun (q27 : ShelfModel.Sample → Gauge) (q28 : Rep q19 a q27) => have q136 := (fun (q39 : Obj.El q40)
                                                                                        (q41 : Reidx q19) (q42 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q41.run i) (q5 (q16.run (q41.run i)))) → ℝ) (q43 : Rep q41.stage q39 q42) =>
                                                                                        have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q41.run i)))
                                                                                        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q3 q16) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q41.run i))) q44 (Rep.reidx (Rep.reidx q6 q16) q41) :); have q46 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q41.run i))) q45 (Rep.reidx (Rep.reidx q8 q16) q41) :); have q47 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q41.run i))) q46 (Rep.reidx (Rep.reidx q10 q16) q41) :); have q48 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q17 (q41.run i)) q47 (@Rep.reidx q19 _ _ _ q17 q18 q41) :);
                                                                                        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q48 :);
                                                                                        have q134 : (∀ (q50 : Obj.El q35) (q51 : Reidx q41.stage) (q52 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q16.run (q41.run (q51.run i))))
                                                                                          (p := q5 (q16.run (q41.run (q51.run i)))) (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i)))))), Rep q51.stage (α := fun
                                                                                          (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q16.run (q41.run (q51.run i)))) (p := q5 (q16.run (q41.run (q51.run i)))) (q17 (q41.run (q51.run i))
                                                                                          (q5 (q16.run (q41.run (q51.run i)))))) q50 q52 → Transfer.Tr q51.stage (delta z q56 q55 q50 = ieval q39 q50) fun (i : ShelfModel.Sample) => HSub.hSub
                                                                                          (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q20 (q41.run (q51.run i)))
                                                                                          (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                          (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                          (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                                                          (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K)) (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run
                                                                                          (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i))))))) (Atlas.len (I := q20 (q41.run (q51.run i))) (Atlas.berth (q17 (q41.run (q51.run i))
                                                                                          (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23
                                                                                          (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run
                                                                                          (q51.run i))))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K))
                                                                                          (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run
                                                                                          (q51.run i))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (I := q20 (q41.run
                                                                                          (q51.run i))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run
                                                                                          (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                          (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                                                          (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K)) (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run
                                                                                          (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i))))))) (Atlas.len (I := q20 (q41.run (q51.run i))) (Atlas.berth (q17 (q41.run (q51.run i))
                                                                                          (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23
                                                                                          (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run
                                                                                          (q51.run i))))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K))
                                                                                          (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run
                                                                                          (q51.run i))))))).2 = (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun
                                                                                          (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip (k₀ := q2 (q16.run (q41.run (q51.run i)))) (p := q5 (q16.run
                                                                                          (q41.run (q51.run i)))) (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))))) ℝ) (q42 (q51.run i)))
                                                                                          (q52 i) : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd
                                                                                          (β := fun (ρ : (_ : Unit) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                          Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd
                                                                                          (β := fun (ρ : Unit) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
                                                                                          Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun (ρ : (_ : Unit) × Type) => Type))) => ρ.fst (β := fun
                                                                                          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type)).fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type)) (Sigma.mk (β := fun
                                                                                          (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Type).snd (β := fun (ρ : Unit) => Type) → ρ.snd (β := fun
                                                                                          (ρ : (_ : Unit) × Type) => Type)) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Type) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Atlas.Chip
                                                                                          (k₀ := q2 (q16.run (q41.run (q51.run i)))) (p := q5 (q16.run (q41.run (q51.run i)))) (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                          (q51.run i))))))) ℝ) (q42 (q51.run i))) (q52 i)).2) := (fun (q50 : Obj.El q35) (q51 : Reidx q41.stage) (q52 : (i : ShelfModel.Sample) → Atlas.Chip
                                                                                        (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i)))))) (q53 : Rep q51.stage q50 q52) => let q57 := (density z q56 q55 q50 :);
                                                                                        let q58 := (density z q55 q56 q50 :); have q61 := (@density._proof_1 qi1 z p q22 q56 q55 q50 :); let q62 := (Transfer.Prog.read
                                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ =>
                                                                                        Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q35 (Transfer.Prog.push
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q59 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q59 q60 q56) q55) q50) q11 q61 :); let q63 := (q62 / Cell.freq q50 :);
                                                                                        have q64 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q63 (area z) :); have q65 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q62
                                                                                        (Cell.freq q50) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q41.run
                                                                                        (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q41) q51) :); have q67 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q41.run (q51.run i)))) q66 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q41) q51) :);
                                                                                        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q41.run (q51.run i)))) q67 (Rep.reidx (Rep.reidx
                                                                                        (Rep.reidx q8 q16) q41) q51) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q41) q51 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q41.run (q51.run i)))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q17 (q41.run (q51.run i))) q70 (@Rep.reidx _ _ _ _ _
                                                                                        (@Rep.reidx q19 _ _ _ q17 q18 q41) q51) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20
                                                                                        (q41.run (q51.run i))) q71 (Rep.reidx (Rep.reidx q21 q41) q51) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ballast._proof_1 qi1 z p e) _
                                                                                        (@Transfer.Prog.models_push _ _ _ _ _ e _ _ q71 (@Rep.reidx _ _ _ e _ (@Rep.reidx q19 _ _ e q23 q24 q41) q51)) :);
                                                                                        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q41.run (q51.run i))) q71 (Rep.reidx
                                                                                        (Rep.reidx q21 q41) q51) :); have q76 := (@Transfer.Prog.models_push q51.stage
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
                                                                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
                                                                                        ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) q54 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q41.run (q51.run i)))⟩, q5
                                                                                        (q16.run (q41.run (q51.run i)))⟩, q7 (q16.run (q41.run (q51.run i)))⟩, q9 (q16.run (q41.run (q51.run i)))⟩, q17 (q41.run (q51.run i))⟩, q20 (q41.run
                                                                                        (q51.run i))⟩) (fun i => Atlas.ballast (q23 (q41.run (q51.run i)))) q75 q74 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@Wind.pen._proof_1 qi1 z p q54) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20
                                                                                        (q41.run (q51.run i))) q72 (Rep.reidx (Rep.reidx q21 q41) q51) :); have q79 := (@Transfer.Prog.models_push q51.stage
                                                                                        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q22 q22) (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Type) (GermKit.U.standard Type) q60 q22) (Wind.pen q54) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q41.run (q51.run i)))⟩, q5 (q16.run (q41.run
                                                                                        (q51.run i)))⟩, q7 (q16.run (q41.run (q51.run i)))⟩, q9 (q16.run (q41.run (q51.run i)))⟩, q17 (q41.run (q51.run i))⟩, q20 (q41.run (q51.run i))⟩, q20
                                                                                        (q41.run (q51.run i))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) q78 q77 :); have q80 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q25 (q41.run (q51.run i))) q75 (Rep.reidx (Rep.reidx q26 q41) q51) :);
                                                                                        have q81 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ a _ (fun i => q27 (q41.run (q51.run i))) q80 (Rep.reidx
                                                                                        (Rep.reidx q28 q41) q51) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@berth._proof_1 qi1 z p s a) _ q81 :);
                                                                                        have q83 := (@Transfer.Prog.models_push q51.stage
                                                                                        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
                                                                                        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q59 (Transfer.Prog.push
                                                                                        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
                                                                                        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q22 q22) (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Type) (GermKit.U.standard Type) q60 q22) (Wind.pen q54)) q55 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q41.run (q51.run i)))⟩, q5 (q16.run (q41.run
                                                                                        (q51.run i)))⟩, q7 (q16.run (q41.run (q51.run i)))⟩, q9 (q16.run (q41.run (q51.run i)))⟩, q17 (q41.run (q51.run i))⟩, q20 (q41.run (q51.run i))⟩, q20
                                                                                        (q41.run (q51.run i))⟩, Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))⟩) (fun i => Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run
                                                                                        (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) q79 q82 :); have q84 := (@Transfer.Prog.models_push q51.stage
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q59 q60 q56 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q41.run (q51.run i)))⟩, q5 (q16.run (q41.run (q51.run i)))⟩, q7
                                                                                        (q16.run (q41.run (q51.run i)))⟩, q9 (q16.run (q41.run (q51.run i)))⟩, q17 (q41.run (q51.run i))⟩, q20 (q41.run (q51.run i))⟩) (fun i => Atlas.Rod.send
                                                                                        (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run
                                                                                        (q51.run i))) (q27 (q41.run (q51.run i))))) q72 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q83) :); have q85 := (@Transfer.Prog.models_push q51.stage
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q59 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q59 q60 q56) q55 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q41.run (q51.run i)))⟩, q5 (q16.run (q41.run
                                                                                        (q51.run i)))⟩, q7 (q16.run (q41.run (q51.run i)))⟩, q9 (q16.run (q41.run (q51.run i)))⟩, q17 (q41.run (q51.run i))⟩, q20 (q41.run
                                                                                        (q51.run i))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                        (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))⟩) (fun i => Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                        (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) q84 q82 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q35 _ q50 _ q52 q85 q53 :); have q87 := (@Transfer.Prog.models_empty q51.stage :);
                                                                                        have q88 := (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q62 _ (fun
                                                                                        (i : ShelfModel.Sample) => Atlas.len (I := q20 (q41.run (q51.run i))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i)))))
                                                                                        (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (Atlas.berth
                                                                                        (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (q52 i)) q87 q88 :);
                                                                                        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q50) _ (@Transfer.Prog.models_push _ _ _ q35 _ q50 _ q52 q71 q53) :);
                                                                                        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq q50) _ (fun i => (Atlas.Chip.cell (q52 i)).b) q89 q90 :);
                                                                                        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q63 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20 (q41.run (q51.run i)))
                                                                                        (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                        (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i)))))
                                                                                        (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (q52 i) / (Atlas.Chip.cell (q52 i)).b) (@Transfer.Prog.models_empty q51.stage)
                                                                                        (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i =>
                                                                                        q2 (q16.run (q41.run (q51.run i)))) q87 (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q41) q51) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (NF.dg._proof_1 q4) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (NF.dg q4) _ (fun i => Nat.cast (Module.finrank ℚ (q2
                                                                                        (q16.run (q41.run (q51.run i)))).K)) q87 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i =>
                                                                                        q20 (q41.run (q51.run i))) q87 (Rep.reidx (Rep.reidx q21 q41) q51) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q22) _ q101 :);
                                                                                        have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q94 _ (fun i => Nat.card (q20 (q41.run (q51.run i)))) q87 q102 :);
                                                                                        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q94) _ q103 :); have q105 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℝ) q11 _ q95 _ (fun i => Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) q100 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        ℝ) q11 _ q96 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K) * Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) q87
                                                                                        (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q105) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run
                                                                                        (q41.run (q51.run i)))) q87 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q41) q51) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q93 _ (fun i => Nat.cast (q7
                                                                                        (q16.run (q41.run (q51.run i))))) q106 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q96 q93) _ q109 :);
                                                                                        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run
                                                                                        (q51.run i)))).K) * Nat.cast (Nat.card (q20 (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i))))) q87 q110 :);
                                                                                        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q93 _ (fun i => Nat.cast (q7 (q16.run (q41.run (q51.run i))))) q111 q108 :);
                                                                                        have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q93) _ q112 :); have q114 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K) * Nat.cast (Nat.card (q20 (q41.run
                                                                                        (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i))))) q92 q113 :);
                                                                                        have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q57 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20 (q41.run (q51.run i)))
                                                                                        (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run
                                                                                        (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i)))))
                                                                                        (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                        (q16.run (q41.run (q51.run i)))).K)) (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))) * Nat.cast (q7
                                                                                        (q16.run (q41.run (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q114) :);
                                                                                        have q116 := (@density._proof_1 qi1 z p q22 q55 q56 q50 :); let q117 := (Transfer.Prog.read
                                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ =>
                                                                                        Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q35 (Transfer.Prog.push
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q59 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q59 q60 q55) q56) q50) q11 q116 :); let q118 := (q117 / Cell.freq q50 :);
                                                                                        have q119 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q118 (area z) :); have q120 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q117
                                                                                        (Cell.freq q50) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ q116 _ (@Transfer.Prog.models_push _ _ _ q35 _ q50 _ q52
                                                                                        (@Transfer.Prog.models_push _ _ _ q59 _ q56 _ _ (@Transfer.Prog.models_push _ _ _ q59 q60 q55 _ _ q72 q82)
                                                                                        (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q83)) q53) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q117 _ (fun
                                                                                        (i : ShelfModel.Sample) => Atlas.len (I := q20 (q41.run (q51.run i))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25
                                                                                        (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17
                                                                                        (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (q52 i)) q87 q121 :);
                                                                                        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq q50) _ (fun i => (Atlas.Chip.cell (q52 i)).b) q122 q90 :);
                                                                                        have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q118 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20 (q41.run (q51.run i)))
                                                                                        (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i)))) (Atlas.Rod.send
                                                                                        (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run
                                                                                        (q51.run i))) (q27 (q41.run (q51.run i))))) (q52 i) / (Atlas.Chip.cell (q52 i)).b) q87 (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q123) :);
                                                                                        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run
                                                                                        (q51.run i)))).K) * Nat.cast (Nat.card (q20 (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run
                                                                                        (q51.run i))))) q124 q113 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q58 _ (fun (i : ShelfModel.Sample) => Atlas.len (I := q20
                                                                                        (q41.run (q51.run i))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run
                                                                                        (q51.run i)))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run (q51.run i))))) (Atlas.berth (q17 (q41.run (q51.run i)) (q5 (q16.run
                                                                                        (q41.run (q51.run i))))) (q25 (q41.run (q51.run i))) (q27 (q41.run (q51.run i))))) (q52 i) / (Atlas.Chip.cell (q52 i)).b / (HMul.hMul (α := ℝ) (Nat.cast
                                                                                        (Module.finrank ℚ (q2 (q16.run (q41.run (q51.run i)))).K)) (Nat.cast (Nat.card (q20 (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q41.run
                                                                                        (q51.run i)))) * Nat.cast (q7 (q16.run (q41.run (q51.run i)))))) q115 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q125) :);
                                                                                        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q57 q58) _ q126 :); have q128 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Type) (GermKit.U.standard Type) _ q35 _ (fun i => Atlas.Chip (q17 (q41.run (q51.run i)) (q5 (q16.run (q41.run (q51.run i)))))) q87
                                                                                        (@Transfer.Prog.rep_readType _ _ _ _ _ q71) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i =>
                                                                                        ℝ) q128 (@Transfer.tr_std q51.stage Type ℝ) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q40 _ q39 _ (fun i => q42
                                                                                        (q51.run i)) q129 (Rep.reidx q43 q51) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q35 _ q50 _ q52 q130 q53 :);
                                                                                        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q35 q11 q39 q50) _ q131 :); (Transfer.tr_eq _ _ (delta z q56 q55 q50)
                                                                                        (ieval q39 q50) _ _ q127 q132 :) :); (@Transfer.tr_all q41.stage q35 (fun i => Atlas.Chip (q17 (q41.run i) (q5 (q16.run (q41.run i))))) (fun i =>
                                                                                        delta z q56 q55 i = ieval q39 i) (fun (i : ShelfModel.Sample) (i_1 : Atlas.Chip (k₀ := q2 (q16.run (q41.run i))) (p := q5 (q16.run (q41.run i))) (q17
                                                                                        (q41.run i) (q5 (q16.run (q41.run i))))) => Atlas.len (I := q20 (q41.run i)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 (q41.run i))))
                                                                                        (Atlas.berth (q17 (q41.run i) (q5 (q16.run (q41.run i)))) (q25 (q41.run i)) (q27 (q41.run i)))) (Atlas.berth (q17 (q41.run i) (q5 (q16.run
                                                                                        (q41.run i)))) (q25 (q41.run i)) (q27 (q41.run i))) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run
                                                                                        (q41.run i))).K)) (Nat.cast (Nat.card (q20 (q41.run i)))) * Nat.cast (q7 (q16.run (q41.run i))) * Nat.cast (q7 (q16.run (q41.run i)))) - Atlas.len
                                                                                        (I := q20 (q41.run i)) (Atlas.berth (q17 (q41.run i) (q5 (q16.run (q41.run i)))) (q25 (q41.run i)) (q27 (q41.run i))) (Atlas.Rod.send (Atlas.Wind.pen
                                                                                        (Atlas.ballast (q23 (q41.run i)))) (Atlas.berth (q17 (q41.run i) (q5 (q16.run (q41.run i)))) (q25 (q41.run i)) (q27
                                                                                        (q41.run i)))) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q41.run i))).K)) (Nat.cast (Nat.card (q20
                                                                                        (q41.run i)))) * Nat.cast (q7 (q16.run (q41.run i))) * Nat.cast (q7 (q16.run (q41.run i)))) = q42 i i_1) q49 q134 :) :);
                                                                                        have q137 := (@Transfer.tr_ex q19 q40 (fun i => Atlas.Chip (q17 i (q5 (q16.run i))) → ℝ) (fun f' => ∀ (i : Obj.El q35), delta z q56 q55 i = ieval f' i)
                                                                                        (fun (i : ShelfModel.Sample) (f' : Atlas.Chip (p := q5 (q16.run i)) (q17 i (q5 (q16.run i))) → ℝ) => ∀ (i_1 : Atlas.Chip (p := q5 (q16.run i)) (q17 i
                                                                                        (q5 (q16.run i)))), Atlas.len (I := q20 i) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 i))) (Atlas.berth (q17 i (q5 (q16.run i))) (q25 i)
                                                                                        (q27 i))) (Atlas.berth (q17 i (q5 (q16.run i))) (q25 i) (q27 i)) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2
                                                                                        (q16.run i)).K)) (Nat.cast (Nat.card (q20 i))) * Nat.cast (q7 (q16.run i)) * Nat.cast (q7 (q16.run i))) - Atlas.len (I := q20 i) (Atlas.berth (q17 i (q5
                                                                                        (q16.run i))) (q25 i) (q27 i)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (q23 i))) (Atlas.berth (q17 i (q5 (q16.run i))) (q25 i)
                                                                                        (q27 i))) i_1 / (Atlas.Chip.cell i_1).b / (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q16.run i)).K)) (Nat.cast (Nat.card (q20 i))) * Nat.cast
                                                                                        (q7 (q16.run i)) * Nat.cast (q7 (q16.run i))) = f' i_1) q38 q136 :); have q140 := (fun (q138 : ShelfModel.Sample) => @q0 (q2 (q16.run q138)) (q5
                                                                                        (q16.run q138)) (q7 (q16.run q138)) (q9 (q16.run q138)) (q17 q138) (q20 q138) (q23 q138) (q25 q138) (q27 q138) :); have q141 := (Transfer.finish (Native
                                                                                        (delta z q56 q55)) _ q137 q140 :); (Transfer.doneBase q19 _ q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Gauge) q142 :) :);
                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stamp) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                        (@Transfer.tr_std q19 Type ℤ) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q148 :) :);
                                                                                        (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Gauge) a) (fixed Stamp) s)
                                                                                        (fixed ℤ) e) (GermKit.U.standard Type) q22) (Native (delta z q56 q55)) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q7 i)
                                                                                        (q9 i)) q15 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                        (@Transfer.tr_std q1 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q156 :) :);
                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q158 :)
                                                                                      exact Transfer.doneClose _ _ q160); clear p s hp hs debt_ballast e md a; intro capture p capture capture capture capture e s a); exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_ballast,hc.panes,div_eq_mul_inv,div_eq_mul_inv]
    exact (((z.runs_slot s).mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toSettings
                                          let q3 := Scale.v q2.G
                                          have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Tropic.Step.one q6
                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                          have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                          let q10 := Scale.v q2.u
                                          let q11 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (d z)) (Scale.v q2.r)) (Scale.v q2.h)) q3) q10)
                                            (slotCap z)) (floorWide z)
                                          have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q11)
                                          have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                          have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                          let q15 : (Hy ℝ) := hnatCast q2.n
                                          let q16 := hintCast e * HPrime.log p / q15
                                          have q17 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 1 q2.bar 17 rfl rfl
                                          have q18 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 0 q7 17 rfl rfl
                                          have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q14)
                                          have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d z))) q9 _ q19
                                            (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                          let q22 := Tropic.Step.two q6
                                          have q23 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 2
                                            (Scale.v q2.h) 17 rfl rfl
                                          have q24 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 3
                                            (Tropic.Step.cost q6 (Scale.v q2.h)) 17 rfl rfl
                                          have q25 := Tropic.Mag.weak _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q11)
                                          have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 _ _ (@Tropic.spot_intro q6 _ 3 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q11 _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q25
                                          have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q18)) _ q26
                                          have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 2 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q27
                                            (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                          have q30 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 4 q3 17 rfl rfl
                                          have q31 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 5
                                            (Tropic.Step.cost q6 q3) 17 rfl rfl
                                          have q32 := Tropic.Mag.weak _ _ _ q22 _ _ q30 _ _ q31 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q6 q11)
                                          have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 q3 _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q11 _ q3 q13)) _ q32
                                          have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q18)) _ q33
                                          have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 4 q3 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q34
                                            (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q36 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q28) q35
                                          have q40 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 7
                                            (hintCast e) 17 rfl rfl
                                          have q41 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 8
                                            (HPrime.log p) 17 rfl rfl
                                          have q42 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))) }) 9
                                            (hintCast e * HPrime.log p) 17 rfl rfl
                                          have q43 := @Eq.refl (Obj.El (fixed ℝ)) (hintCast e * HPrime.log p)
                                          have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) q15 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                          have q53 := fun (q50 : Tropic.Good q6 false false (Tropic.Op.inv q6 q15)) => have q52 := (Iff.mp (@Tropic.Step.inv_good q6 q15 _ rfl _ _) q50 :); (Tropic.Step.cmp_z _ _ _ _ q51 q52 :)
                                          have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                          have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q18)) _ (@Tropic.Mag.plus q6 _ q11 _ (@Tropic.Mag.marked q6 _ q11 _ _
                                            (@Tropic.spot_intro q6 _ 13 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q11 _ _ q12)) _ (@Tropic.Mag.weak q6 _ q11 q22 _ _ (@Tropic.spot_intro q6 _ 12 _ 17 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 _ 13 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q10 _ q7 q64) (Tropic.Mag.twoMark q6 q11)))
                                          have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 12 _ 17 rfl rfl) q64 q9 _ q65 (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q68 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                          have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                          have q70 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 14 (floorWide z) 17 rfl rfl
                                          have q71 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 15 (Tropic.Step.cost q6 (floorWide z)) 17 rfl rfl
                                          have q72 := Tropic.Mag.weak _ _ _ q22 _ _ q70 _ _ q71 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q6 q11)
                                          have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 _ _ (@Tropic.spot_intro q6 _ 15 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q11 _ _ (Tropic.Mag.rootMark q6 q11))) _ q72
                                          have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q18)) _ q73
                                          have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 14 _ 17 rfl rfl) q68 q9 _ q74 (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q76 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                          have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                          have q78 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 16 (Scale.v (d z)) 17 rfl rfl
                                          have q79 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2.bar) (Tropic.fork q6 2 (fun h => Scale.v q2.h)
                                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 6 (fun h =>
                                                                                q16) (Tropic.fork q6 7 (fun h => hintCast e) fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                            hintCast e * HPrime.log p) fun h => Tropic.Op.inv q6 q15) (Tropic.fork q6 11 (fun h => hintCast e / q15) fun h => slotCap z)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6
                                            (slotCap z)) fun h => floorWide z) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 16 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v
                                            (d z)))))) }) 17 (Tropic.Step.cost q6 (Scale.v (d z))) 17 rfl rfl
                                          have q80 := Tropic.Mag.weak _ _ _ q22 _ _ q78 _ _ q79 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q6 q11)
                                          have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 _ _ (@Tropic.spot_intro q6 _ 17 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 q11 _ _ q14)) _ q80
                                          have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q18)) _ q81
                                          have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 16 _ 17 rfl rfl) q76 q9 _ q82 (@Tropic.checked q6 _ _ 17 rfl rfl)
                                          have q85 := fun (q1 : ¬Grow q3 (fare z p e) 1) => have q39 := (fun (q37 : Tropic.Good q6 false false (hintCast e * HPrime.log p)) => Tropic.Step.cmp_z q6 q3 q16 q7 q1
                                            (@Tropic.Step.prod_left q6 _ _ q16 (@Tropic.Op.divRow q6 _ q15) q37) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ q40 _ _ q41 _ _ q42 q43 q39 :); have q45 := (Tropic.Mag.plus _ _ _ _
                                            (Tropic.Mag.ofUnit _ _ q11 _ q44) _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofMul q6 _ _ _ q42 _ _ (@Tropic.spot_intro q6 _ 10 _ 17 rfl rfl) q16 _ (@Tropic.spot_intro q6 _ 6 q16 17 rfl rfl)
                                            (@Tropic.Op.divRow q6 _ q15) (@Tropic.Step.cmp_z q6 q3 q16 q7 q1))) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _
                                            (@Tropic.Mag.ofOne q6 _ _ q18))) _ q45 :); have q49 := (fun (q47 : Tropic.Good q6 false false (hintCast e)) => Tropic.Step.cmp_z q6 q3 q16 q7 q1 (@Tropic.Step.prod_left q6 _ _ q16
                                            (@Tropic.Op.divRow q6 _ q15) (@Tropic.Step.prod_left q6 _ _ _ q43 q47)) :); have q54 := (Tropic.Step.prod_nz q6 (hintCast e) (Tropic.Op.inv q6 q15) (hintCast e / q15) (Tropic.Op.divRow q6
                                            (hintCast e) q15) q49 q53 :); have q55 := (Tropic.Mag.ofMul _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 10 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 11 _ 17 rfl rfl) (Tropic.Op.divRow q6
                                            (hintCast e) q15) q54 :); have q56 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q55) :); have q59 := (fun (q57 : Tropic.Good q6 false false (HPrime.log p)) =>
                                            Tropic.Step.cmp_z q6 q3 q16 q7 q1 (@Tropic.Step.prod_left q6 _ _ q16 (@Tropic.Op.divRow q6 _ q15) (@Tropic.Step.prod_right q6 _ _ _ q43 q57)) :);
                                            have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q18 (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) q59 (@Tropic.Mag.rightMark q6 q11 _ q10 (Tropic.Mag.leftMark _ _ _ _ q12)) :);
                                            have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q3 _ _ (@Tropic.spot_intro q6 _ 11 _ 17 rfl rfl) q7 _ q18 md q54 (@Tropic.Mag.rightMark q6 q11 _ q3 q13)) _ q60 :);
                                            have q62 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q56 _ q61) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q6 _ 6 q16 17 rfl rfl) q1 q9 _ q62
                                            (@Tropic.checked q6 _ _ 17 rfl rfl) :); have q67 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q63) q66 :); have q84 := (Tropic.Mag.joinOut _ _ _ _
                                            (Tropic.Mag.joinOut _ _ _ _ q67 q75) q83 :); (Tropic.Mag.finish _ _ q84 :)
                                          exact Classical.byContradiction q85))).mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1
                                                                                                let q2 := z.toSettings
                                                                                                let q3 := Scale.v q2.G
                                                                                                let q4 := Cell.pitch c s
                                                                                                have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                let q8 := Tropic.Step.one q7
                                                                                                have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                                have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                let q12 := Tropic.Step.zero q7
                                                                                                have q13 := Tropic.Step.inv_good q7 q4 (q4⁻¹) rfl false false
                                                                                                have q17 := fun (q11 : Tropic.Good q7 false false q4) => have q14 := (Tropic.Step.of_zero q7 (q4⁻¹) true (Iff.mpr q13 q11) :);
                                                                                                  have q15 := (Iff.mp (Tropic.Step.inv_good q7 q4 (q4⁻¹) rfl true true) q14 :);
                                                                                                  (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q12 q4) (@Cell.pitch_pos qi1 z p c s) q15 :)
                                                                                                let q18 := HB.a (Slot.I s)
                                                                                                let q19 := (Slot.a s)⁻¹
                                                                                                let q20 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8)
                                                                                                                                   fun h => q4⁻¹) (Tropic.fork q7 2 (fun h => q4) fun h => q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
                                                                                                                                   q19) fun h => Tropic.Step.cost q7 (slotCap z)) (Tropic.fork q7 6 (fun h => slotCap z) (Tropic.fork q7 7
                                                                                                                                   (fun h => floorWide z) fun h => Tropic.Step.cost q7 (floorWide z))))) (Tropic.fork q7 12 (Tropic.fork q7 10
                                                                                                  (Tropic.fork q7 9 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q7 (Scale.v (d z))) (Tropic.fork q7 11 (fun h => q2.bar) fun h =>
                                                                                                  Scale.v q2.h)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) fun h => q3) (Tropic.fork q7 15 (fun h =>
                                                                                                  Tropic.Step.cost q7 q3) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q4 q18) fun h => Tropic.Op.sub q7 q19 (slotCap z))))) }
                                                                                                have q21 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 (q4⁻¹) 15 rfl rfl) (@Eq.refl
                                                                                                  (Obj.El (fixed ℝ)) (q4⁻¹)) q17
                                                                                                let q22 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (slotCap z)) (floorWide z))
                                                                                                  (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                                                                have q23 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q21)
                                                                                                have q28 := fun (q24 : Tropic.Good q7 false false q18) => have q25 := (Iff.mpr (Tropic.Step.inv_good q7 q18 q19 rfl false false) q24 :);
                                                                                                  have q26 := (Iff.mp (Tropic.Step.inv_good q7 q18 q19 rfl true true) (Tropic.Step.of_zero q7 q19 true q25) :);
                                                                                                  (@Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s)) q26 :)
                                                                                                have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) rfl q28
                                                                                                have q30 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.ofUnit _ _ q22 _ q29)
                                                                                                have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 15 rfl rfl))) _ q30
                                                                                                have q32 := Tropic.spot_intro q7 q20 5 (Tropic.Step.cost q7 (slotCap z)) 15 rfl rfl
                                                                                                have q33 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.rootMark q7 q22)))
                                                                                                have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                                                                have q35 := Tropic.spot_intro q7 q20 6 (slotCap z) 15 rfl rfl
                                                                                                have q36 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (slotCap z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                let q37 := Tropic.Step.two q7
                                                                                                have q38 := Tropic.Mag.weak _ _ _ q37 _ _ q35 _ _ q32 (Tropic.Step.cost_lb q7 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                                  (Tropic.Mag.twoMark q7 q22)
                                                                                                have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q32 q34) _ q38
                                                                                                have q41 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _
                                                                                                  (@Tropic.spot_intro q7 q20 16 _ 15 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q7 q4 q18)))
                                                                                                have q45 := fun (q43 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q18)) => Iff.mp (Tropic.Op.ltNot q7 q18 q4) (And.left
                                                                                                  (@Cell.Lit.pitch qi1 _ _ _ _ hc hs)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q18) (@Tropic.Step.sign_cover q7 _ q43))
                                                                                                have q46 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q20 16 _ 15 rfl rfl) (Classical.byContradiction q45)
                                                                                                have q49 := fun (q40 : ¬Tropic.Cmp q7 q37 q18 q4) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                  (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl) q40 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 15 2))) q42 (Tropic.Pack.spot (Nat.pow 15 16)) q46 :);
                                                                                                  (Tropic.Lin.finish q7 q20 true q18 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                     (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0 (@Tropic.checked q7 q20 _ 15 rfl rfl) (@Iff.mp _ _
                                                                                                  (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s))) :)
                                                                                                have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl)
                                                                                                  (Classical.byContradiction q49) q28 (Tropic.Mag.twoMark q7 q22)
                                                                                                have q52 := Tropic.spot_intro q7 q20 17 (Tropic.Op.sub q7 q19 (slotCap z)) 15 rfl rfl
                                                                                                have q53 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q19 (slotCap z))) (Tropic.Op.leSub q7 q19 (slotCap z)) (And.left
                                                                                                  (@And.right _ _ hs))
                                                                                                have q58 := fun (q56 : Tropic.Good q7 true true q19) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos
                                                                                                  (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q18 q19 rfl true true) q56)
                                                                                                have q60 := fun (q51 : ¬Tropic.Promo q7 true q19 (slotCap z)) => have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 15 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
                                                                                                  (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q52 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q19 _
                                                                                                  (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 15 rfl rfl) _ _ q35 q19 _ (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q7 q19 _))) _ q54 :); (Tropic.Lin.finish q7 q20 true q19 true (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                                                                              (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                              (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                                                                                                                                              (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                              (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) q55 0
                                                                                                                                              (@Tropic.checked q7 q20 _ 15 rfl rfl) q58 :)
                                                                                                have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                                                                                                have q64 := fun (q62 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q12 q18)
                                                                                                  (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q18 q19 rfl true true) (@Tropic.Step.of_zero q7 q19 _ q62))
                                                                                                have q65 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) _ _ q35 q61 q64 (Tropic.Mag.twoMark q7 q22)
                                                                                                have q66 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q50 _ q65)
                                                                                                have q67 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                                                                                                have q69 := Tropic.spot_intro q7 q20 7 (floorWide z) 15 rfl rfl
                                                                                                have q70 := @Iff.mp _ (¬Tropic.Cmp q7 (slotCap z) (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl)
                                                                                                have q72 := Tropic.spot_intro q7 q20 8 (Tropic.Step.cost q7 (floorWide z)) 15 rfl rfl
                                                                                                have q73 := Tropic.Mag.marked _ _ _ _ _ q72 (@Tropic.Mag.rightMark q7 q22 _ _ q33)
                                                                                                have q74 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                                have q75 := Tropic.Mag.weak _ _ _ q37 _ _ q69 _ _ q72 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                                                                  (Tropic.Mag.twoMark q7 q22)
                                                                                                have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                                                                have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q69 q70 q10 _ q76
                                                                                                  (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                have q78 := Tropic.spot_intro q7 q20 9 (Scale.v (d z)) 15 rfl rfl
                                                                                                have q79 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                                have q80 := Tropic.spot_intro q7 q20 10 (Tropic.Step.cost q7 (Scale.v (d z))) 15 rfl rfl
                                                                                                have q81 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.rootMark q7 q22)))
                                                                                                have q82 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (Scale.v (d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                                have q83 := Tropic.Mag.weak _ _ _ q37 _ _ q78 _ _ q80 (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q82)
                                                                                                  (Tropic.Mag.twoMark q7 q22)
                                                                                                have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q80 q81) _ q83
                                                                                                have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ q84
                                                                                                have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q78 q79 q10 _ q85
                                                                                                  (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 q2.bar 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl)
                                                                                                  (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 q22 _ _ (@Tropic.Mag.leftMark q7 q22 _ _
                                                                                                  (@Tropic.Mag.rootMark q7 q22)))
                                                                                                have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q7 q20 11 q2.bar 15 rfl rfl) q9 q10 _ q88 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                have q90 := Tropic.spot_intro q7 q20 12 (Scale.v q2.h) 15 rfl rfl
                                                                                                have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 13 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ _
                                                                                                  (@Tropic.Mag.rootMark q7 q22))
                                                                                                have q92 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                                                have q93 := Tropic.Mag.weak _ _ _ q37 _ _ q90 _ _ (@Tropic.spot_intro q7 q20 13 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h))
                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q7 q22)
                                                                                                have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                                                                                have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                  (@And.right _ _ q5))) q10 _ q94 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                have q97 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                                                                have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 15 _ 15 rfl rfl) q97
                                                                                                have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                                                have q100 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 14 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 15 _ 15 rfl rfl)
                                                                                                  (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q7 q22)
                                                                                                have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
                                                                                                have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 14 q3 15 rfl rfl)
                                                                                                  (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q101 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                have q104 := fun (q1 : ¬Grow q3 q4⁻¹ 1) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q7 q20 1 (q4⁻¹) 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q31 _ q66) q67 :); have q87 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                  (Tropic.Mag.joinOut _ _ _ _ q68 q77) q86 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) q95 :);
                                                                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) :)
                                                                                                exact Classical.byContradiction q104)))
  · intro c hc
    rw [delta_ballast,Cell.panes_off hc,runs_zero,mul_zero,zero_div]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
     have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 0 (0 - 0) 5 rfl rfl
     have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3 }) 1 (Tropic.Step.zero q3) 5 rfl rfl
     have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
     let q9 := Tropic.Step.one q3
     have q11 := And.right (And.right (Settings.gaps z.toSettings))
     have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (d z)) z.bar q9) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
     have q13 := Tropic.Step.cmp_link q3 (Scale.v z.r) z.bar q9 (And.left (And.right q11)) (Tropic.Step.cmp_z _ _ _ _ q12)
     have q16 := fun (q1 : ¬AlmostEq (Scale.v z.G) 0 0) => have q10 := (fun (q8 : ¬Tropic.Cmp q3 (Scale.v z.G) q9 (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q14 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q10) q13 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q7) 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
     exact Classical.byContradiction q16)

lemma debt_sep :
    z.debt (z.plain (p := p) s) (z.berth s .sep) =ₐ[z.G.v]
      s.t * s.nu * z.k.diff p / 2 := by
  rw [show s.t * s.nu * z.k.diff p / 2 =
      (z.k.diff p / 2 * s.t ^ 2) * (s.a⁻¹ - s.b⁻¹) by rw [Slot.nu]; ring,debt_eval]
  refine z.altitude_total hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toSettings
                                     let q3 := z.k
                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q5 := NF.diff q3 p / 2
                                     let q6 := q5 * Slot.t s ^ 2
                                     have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                     let q10 := Tropic.Step.one q9
                                     have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (d z)) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                     have q12 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q2.bar q10 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q11)
                                     have q14 := Tropic.Op.ltNot q9 (Tropic.Step.zero q9) (Slot.t s)
                                     have q16 := fun (q13 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) q14 (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q13)
                                     let q17 := Tropic.Op.sub q9 (NF.diff q3 p) (NF.rd q3)
                                     let q18 := Scale.v q2.G
                                     let q19 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q6) (Tropic.fork q9 2 (fun h => Slot.t s)
                                                                        (Tropic.fork q9 3 (fun h => Slot.t s ^ 2) fun h => q5))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Tropic.Step.cost q9 (slotCap z)) fun h => slotCap z)
                                                                        (Tropic.fork q9 7 (fun h => NF.rd q3) (Tropic.fork q9 8 (fun h => q17) fun h => floorWide z)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h =>
                                       Tropic.Step.cost q9 (floorWide z)) fun h => Scale.v (d z)) (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 (Scale.v (d z))) (Tropic.fork q9 13 (fun h => q2.bar) fun h => Scale.v q2.h)))
                                       (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 (Scale.v q2.h)) fun h => q18) (Tropic.fork q9 17 (fun h => Tropic.Step.cost q9 q18) (Tropic.fork q9 18 (fun h => NF.diff q3 p)
                                       fun h => Tropic.Op.sub q9 (Slot.t s) (slotCap z))))) }
                                     have q20 := Tropic.spot_intro q9 q19 3 (Slot.t s ^ 2 :) 25 rfl rfl
                                     have q21 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q19 2 (Slot.t s) 25 rfl rfl) _ _ q20 _ (@Eq.refl (Obj.El (fixed ℝ)) (Slot.t s ^ 2 :)) q16
                                     let q22 := Scale.v q2.u
                                     have q23 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 (slotCap z)) (floorWide z)) (Scale.v (d z)))
                                       (Scale.v q2.r)) (Scale.v q2.h)) q22) _ q21
                                     have q25 := Tropic.spot_intro q9 q19 5 (Tropic.Step.cost q9 (slotCap z)) 25 rfl rfl
                                     have q26 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 (slotCap z)) (floorWide z)) (Scale.v (d z)))
                                       (Scale.v q2.r)) (Scale.v q2.h)) q22)
                                     have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                                     have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27)
                                     have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
                                     have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q29) 2
                                     have q31 := Tropic.spot_intro q9 q19 6 (slotCap z) 25 rfl rfl
                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q22 (slotCap z) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                     let q33 := Tropic.Step.two q9
                                     have q34 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 (slotCap z)) (floorWide z)) (Scale.v (d z)))
                                       (Scale.v q2.r)) (Scale.v q2.h)) q22)
                                     have q35 := Tropic.Mag.weak _ _ _ q33 _ _ q31 _ _ q25 (Tropic.Step.cost_lb q9 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q32) q34
                                     have q36 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.times _ _ _ _ q35 2)
                                     have q38 := Tropic.spot_intro q9 q19 18 (NF.diff q3 p) 25 rfl rfl
                                     have q39 := Tropic.Lin.ofGood _ _ true q17 false _ _ q38 (NF.diff_nonneg q3 p)
                                     have q45 := Tropic.Op.flipMul q9 (NF.diff q3 p) (Tropic.Op.inv q9 2) q5 (Tropic.Op.divRow q9 (NF.diff q3 p) 2)
                                     have q46 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                     have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) _ _ q38 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q45 q46)
                                     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 q17 _ (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7
                                       (NF.rd q3) 25 rfl rfl) _ _ q38 (@Tropic.Op.subRow q9 _ _)))
                                     have q57 := Tropic.spot_intro q9 q19 19 (Tropic.Op.sub q9 (Slot.t s) (slotCap z)) 25 rfl rfl
                                     have q58 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) (slotCap z))) (Tropic.Op.leSub q9 (Slot.t s) (slotCap z)) (And.right (@And.right _ _ hs))
                                     have q62 := fun (q56 : ¬Tropic.Promo q9 true (Slot.t s) (slotCap z)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                       (@Tropic.Lin.ofZero q9 q19 _ _ _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 19 _ 25 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q9 q19 2 (Slot.t s) 25 rfl rfl)
                                       (@Tropic.Op.subRow q9 _ _))) _ q59 :); (Tropic.Lin.finish q9 q19 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q9 q19 2 (Slot.t s) 25 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))) q60 0
                                                                                 (@Tropic.checked q9 q19 _ 25 rfl rfl) (@Iff.mp _ _ q14 (Slot.t_pos s)) :)
                                     have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                     have q64 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q9 q19 2 (Slot.t s) 25 rfl rfl) _ _ q31 q63 q16 q34
                                     have q68 := Tropic.spot_intro q9 q19 9 (floorWide z) 25 rfl rfl
                                     have q69 := @Iff.mp _ (¬Tropic.Cmp q9 (slotCap z) (floorWide z) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                     have q70 := Tropic.spot_intro q9 q19 10 (Tropic.Step.cost q9 (floorWide z)) 25 rfl rfl
                                     have q71 := @Iff.mp _ (¬Tropic.Cmp q9 q22 (floorWide z) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                     have q72 := Tropic.Mag.weak _ _ _ q33 _ _ q68 _ _ q70 (Tropic.Step.cost_lb q9 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q71) q34
                                     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q19 _ _ _ (@Tropic.spot_intro q9 q19 10 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q28)) _ q72
                                     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl))) _ q73
                                     have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ q68 q69 q12 _ q74 (@Tropic.checked q9 q19 _ 25 rfl rfl)
                                     have q76 := Tropic.spot_intro q9 q19 11 (Scale.v (d z)) 25 rfl rfl
                                     have q77 := @Iff.mp _ (¬Tropic.Cmp q9 (floorWide z) (Scale.v (d z)) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                     have q78 := Tropic.spot_intro q9 q19 12 (Tropic.Step.cost q9 (Scale.v (d z))) 25 rfl rfl
                                     have q79 := @Iff.mp _ (¬Tropic.Cmp q9 q22 (Scale.v (d z)) q10) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                     have q80 := Tropic.Mag.weak _ _ _ q33 _ _ q76 _ _ q78 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q79) q34
                                     have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q19 _ _ _ (@Tropic.spot_intro q9 q19 12 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27))) _ q80
                                     have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl))) _ q81
                                     have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ q76 q77 q12 _ q82 (@Tropic.checked q9 q19 _ 25 rfl rfl)
                                     have q86 := Tropic.spot_intro q9 q19 14 (Scale.v q2.h) 25 rfl rfl
                                     have q87 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.r) (Scale.v q2.h) q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q7))
                                     have q88 := Tropic.Mag.weak _ _ _ q33 _ _ q86 _ _ (@Tropic.spot_intro q9 q19 15 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q87) q34
                                     have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q19 _ _ _ (@Tropic.spot_intro q9 q19 15 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26))) _ q88
                                     have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl))) _ q89
                                     have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ q86 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q7))) q12 _ q90
                                       (@Tropic.checked q9 q19 _ 25 rfl rfl)
                                     have q92 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.h) q18 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q7))
                                     have q93 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q9 q19 16 q18 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 17 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q92) q34
                                     have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q19 _ q18 _ (@Tropic.spot_intro q9 q19 17 _ 25 rfl rfl) (@Tropic.Mag.leftMark q9 _ q18 _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ q93
                                     have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl))) _ q94
                                     have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 16 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                       (@And.right _ _ q7))) q12 _ q95 (@Tropic.checked q9 q19 _ 25 rfl rfl)
                                     have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ q31 q32 q12 _ (@Tropic.Mag.plus q9 q19 _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _
                                       (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q19 _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q29) _ q35)) (@Tropic.checked q9 q19 _ 25 rfl rfl)
                                     have q118 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) 2)
                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 25 8)))))))) 25 rfl rfl
                                     have q124 := fun (q1 : ¬Scale.Mod q2.G q6) => have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofMul q9 q19 q5 _
                                       (@Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) _ _ q20 q6 _ (@Tropic.spot_intro q9 q19 1 q6 25 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q18 q6 q10 q1))) :); have q50 := (Tropic.Mag.plus _ _ _ _
                                       (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofMul q9 q19 q5 _ (Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) _ _ q20 q6 _ (Tropic.spot_intro q9 q19 1 q6 25 rfl rfl) rfl
                                       (@Tropic.Step.cmp_z q9 q18 q6 q10 q1))) _ q30 :); have q53 := (fun (q51 : Tropic.Good q9 false false q5) => have q52 := (Tropic.Step.prod_left q9 q5 (Slot.t s ^ 2 :) q6 rfl q51 :);
                                       (Tropic.Step.cmp_z q9 q18 q6 q10 q1 q52 :) :); have q100 := (fun (q49 : Tropic.Cmp q9 q33 q5 (NF.rd q3)) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 7
                                       (NF.rd q3) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q49 q53) (@Tropic.Mag.rightMark q9 _ _ q22 q26) :); have q55 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.times _ _ _ _ q35 2) _ q54 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q19 _ q33 q5 _ (Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7
                                       (NF.rd q3) 25 rfl rfl) q49 q53 q34) _ (Tropic.Mag.times _ _ _ _ q64 2) :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q50) _ (Tropic.Mag.plus _ _ _ _ q55 _ q65) :);
                                       have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q6 25 rfl rfl) q1 q12 _ q66 (@Tropic.checked q9 q19 _ 25 rfl rfl) :);
                                       have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q75) q83 :); have q85 := (Tropic.Mag.joinOut _ _ _ _ q84 (@Tropic.Mag.forceOut q9 q19 _ _ q10 _
                                       (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 13 _ 25 rfl rfl) q11 q12 _ (@Tropic.Mag.weak q9 q19 _ _ _ _ (@Tropic.spot_intro q9 q19 13 _ 25 rfl rfl) q10 _
                                       (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q9 _ _ _ q27)) (@Tropic.checked q9 q19 _ 25 rfl rfl)) :);
                                       have q97 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q91) q96 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q98) :) :);
                                       have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q19 7 (NF.rd q3) 25 rfl rfl) q100 :); have q106 := (fun (q44 : ¬Tropic.Cmp q9 q33 q5 q17) =>
                                       have q102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl) q44 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q101 (Tropic.Pack.spot
                                       (Nat.pow 25 8)) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q48) _ q103 :); (Tropic.Lin.finish q9 q19 false q5 false (Tropic.Pack.spot (Nat.pow 25 4))
                                       (Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 25 18)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 25 18)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8)))) q104 1 (@Tropic.checked q9 q19 _ 25 rfl rfl) q53 :) :); have q109 := (fun
                                       (q43 : Tropic.Good q9 true false q17) => have q107 := (Tropic.Step.sign_zero _ _ q43 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ _) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q106) q53 q107 :) :); have q111 := (fun (q37 : ¬Tropic.Cmp q9 q33 q17 (NF.rd q3)) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 7
                                       (NF.rd q3) 25 rfl rfl) q37 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 18)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q40 :);
                                       have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ q17 _ (@Tropic.Lin.radd q9 q19 q17 _ (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7
                                       (NF.rd q3) 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 18 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q41 :); (Tropic.Lin.finish q9 q19 true q17 false (Tropic.Pack.spot (Nat.pow 25 8))
                                       (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 25 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) q42 0 (@Tropic.checked q9 q19 _ 25 rfl rfl) q109 :) :);
                                       have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q53 :); have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q112 :);
                                       have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 7 (NF.rd q3) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) (mod_rd z) q113 (@Tropic.Mag.rightMark q9 _ _ q22 q26) :);
                                       have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.weak q9 q19 _ q33 q5 _ (Tropic.spot_intro q9 q19 4 q5 25 rfl rfl) q17 _ (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl)
                                       (Classical.byContradiction q106) q53 q34) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q9 q19 _ _ (Tropic.Mag.times _ _ _ _ q64 2) _ (@Tropic.Mag.weak q9 q19 _ q33 q17 _
                                       (Tropic.spot_intro q9 q19 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7 (NF.rd q3) 25 rfl rfl) (Classical.byContradiction q111) q112 q34)) :); have q117 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.plus _ _ _ _ q24 _ q36) _ q116 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _
                                       (Tropic.spot_intro q9 q19 1 q6 25 rfl rfl) q1 q12 _ q117 q118 :); have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q119 q75) q83 :); have q121 := (Tropic.Mag.joinOut _ _ _ _ q120
                                       (@Tropic.Mag.forceOut q9 q19 _ _ q10 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 13 _ 25 rfl rfl) q11 q12 _ (@Tropic.Mag.weak q9 q19 _ _ _ _
                                       (@Tropic.spot_intro q9 q19 13 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q9 q19 0 q10 25 rfl rfl) (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q9 _ _ _ q27))
                                       (@Tropic.checked q9 q19 _ 25 rfl rfl)) :); have q122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q91) q96 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q98) :)
                                     exact Classical.byContradiction q124)) _ (by (suffices q0 : ∀ (capture : StationField), ∀ {x8 : Nat.Primes}, ∀ (x9 : ℕ), ∀ (x10 : ℝ), ∀ (x11 : (p : Nat.Primes) → Atlas capture p x9 x10), ∀ (x12 : Type), ∀ {x13 : Stamp}, @Exists (Atlas.Chip (x11 x8) → ℝ) (fun (f' : Atlas.Chip (x11 x8) → ℝ) => ∀ (i : Atlas.Chip (x11 x8)), @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len capture x8 x9 x10 (x11 x8) x12 (@Atlas.berth capture x8 x9 x10 (x11 x8) x12 x13 (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) (@Atlas.berth capture x8 x9 x10 (x11 x8) x12 x13 (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) i) ((Atlas.Chip.cell i).b)) (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Module.finrank ℚ capture.K _ _ (@Algebra.toModule ℚ capture.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring (@DivisionRing.toRatAlgebra capture.K _ (NF.dg._proof_2 ⟨PUnit.unit, capture⟩))))) (Nat.cast (Nat.card x12))) (Nat.cast x9)) (Nat.cast x9))) (@HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len capture x8 x9 x10 (x11 x8) x12 (@Atlas.berth capture x8 x9 x10 (x11 x8) x12 x13 (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 1))) 0)) (@Atlas.berth capture x8 x9 x10 (x11 x8) x12 x13 (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 Mode.canon._proof_1 (nat_lit 0))) 0)) i) ((Atlas.Chip.cell i).b)) (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Module.finrank ℚ capture.K _ _ (@Algebra.toModule ℚ capture.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring (@DivisionRing.toRatAlgebra capture.K _ (NF.dg._proof_2 ⟨PUnit.unit, capture⟩))))) (Nat.cast (Nat.card x12))) (Nat.cast x9)) (Nat.cast x9)))) (f' i)) from (by
                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                      rename_i qi1
                                                                                      let q4 := z.k
                                                                                      let q11 := fixed ℝ
                                                                                      let q22 := z.L
                                                                                      let q31 := chip z p
                                                                                      let q36 := Arr q31 q11
                                                                                      let q50 : (soil z p) := plain z s
                                                                                      let q51 : (soil z p) := berth z s Mode.sep
                                                                                      let q54 := parcel z p q22
                                                                                      let q55 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                                                        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
                                                                                        ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                                                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                                        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22
                                                                                      let q83 : (Hy ℝ) := hnatCast z.n
                                                                                      let q84 := hcard q22
                                                                                      let q85 : (Hy ℝ) := hnatCast q84
                                                                                      let q86 := NF.dg q4 * q85
                                                                                      have q87 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q4) q85
                                                                                      have q146 := fun (q1 : ShelfModel.Stage) => have q144 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) =>
                                                                                        have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                        have q142 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q140 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) =>
                                                                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q138 := (fun (q9 : ShelfModel.Sample → ℝ)
                                                                                        (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _
                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q136 := (fun (q16 : Reidx q1)
                                                                                        (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7 (q16.run i)) (q9 (q16.run i))) => let q19 := (q16.stage :); fun
                                                                                        (q18 : Rep q19 (maps z) q17) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run i))
                                                                                        (@Transfer.Prog.models_empty q19) (Rep.reidx q3 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5
                                                                                        (q16.run i)) q25 (Rep.reidx q6 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q26
                                                                                        (Rep.reidx q8 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q27 (Rep.reidx q10 q16) :);
                                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q17 q28 q18 :);
                                                                                        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q17 i (q5 (q16.run i)))) (@Transfer.Prog.models_empty q19) q30 :);
                                                                                        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q32 (@Transfer.tr_std q19 Type ℝ) :);
                                                                                        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q134 := (fun (q20 : ShelfModel.Sample → Type)
                                                                                        (q21 : Rep q19 q22 q20) => have q132 := (fun (q23 : ShelfModel.Sample → Stamp) (q24 : Rep q19 s q23) => have q126 := (fun (q35 : Obj.El q36)
                                                                                        (q37 : Reidx q19) (q38 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q37.run i) (q5 (q16.run (q37.run i)))) → ℝ) (q39 : Rep q37.stage q35 q38) =>
                                                                                        have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q37.run i)))
                                                                                        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q16) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q6 q16) q37) :); have q42 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q37.run i))) q41 (Rep.reidx (Rep.reidx q8 q16) q37) :); have q43 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q37.run i))) q42 (Rep.reidx (Rep.reidx q10 q16) q37) :); have q44 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q17 (q37.run i)) q43 (@Rep.reidx q19 _ _ _ q17 q18 q37) :);
                                                                                        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q44 :);
                                                                                        have q124 : (∀ (q46 : Obj.El q31), ∀ (q47 : Reidx q37.stage), ∀ (q48 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q37.run (q47.run i)) (q5 (q16.run
                                                                                          (q37.run (q47.run i)))))), (Rep q47.stage q46 q48) → @Transfer.Tr q47.stage (delta z q50 q51 q46 = ieval q35 q46) (fun (i : ShelfModel.Sample) =>
                                                                                          @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun
                                                                                          (ρ : Unit) => Real) Unit.unit (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real
                                                                                          (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Atlas.len (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (@Atlas.berth (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 0)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (@Atlas.berth (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 1)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (q48 i)) (@Atlas.Chip.cell (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q48 i)).b)
                                                                                          (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real
                                                                                          (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K Rat.semiring (@Semiring.toAddCommMonoid (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))) (@Algebra.toModule Rat (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K Rat.commSemiring (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))
                                                                                          (@DivisionRing.toRatAlgebra (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toDivisionRing (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).field) (@to_charZero (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).nf))))) (@Nat.cast Real Real.instNatCast (Nat.card (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
                                                                                          (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Atlas.len (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (@Atlas.berth (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 1)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (@Atlas.berth (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 0)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (q48 i)) (@Atlas.Chip.cell (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q48 i)).b)
                                                                                          (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real
                                                                                          (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K Rat.semiring (@Semiring.toAddCommMonoid (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))) (@Algebra.toModule Rat (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K Rat.commSemiring (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))
                                                                                          (@DivisionRing.toRatAlgebra (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toDivisionRing (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).field) (@to_charZero (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).nf))))) (@Nat.cast Real Real.instNatCast (Nat.card (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real)
                                                                                          (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
                                                                                          (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Atlas.len (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (@Atlas.berth (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 0)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (@Atlas.berth (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 1)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (q48 i)) (@Atlas.Chip.cell (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q48 i)).b)
                                                                                          (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real
                                                                                          (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K Rat.semiring (@Semiring.toAddCommMonoid (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))) (@Algebra.toModule Rat (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K Rat.commSemiring (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))
                                                                                          (@DivisionRing.toRatAlgebra (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toDivisionRing (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).field) (@to_charZero (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).nf))))) (@Nat.cast Real Real.instNatCast (Nat.card (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
                                                                                          (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Atlas.len (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (@Atlas.berth (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 1)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (@Atlas.berth (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q20 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (q23 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) { shape := @OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat
                                                                                                                              (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2)
                                                                                                                              (instOfNatNat (nat_lit 2)))) (nat_lit 0)), shift := @OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)) })
                                                                                          (q48 i)) (@Atlas.Chip.cell (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))) (q48 i)).b)
                                                                                          (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real
                                                                                          (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K Rat.semiring (@Semiring.toAddCommMonoid (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))) (@Algebra.toModule Rat (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K Rat.commSemiring (@DivisionSemiring.toSemiring (q2 (@Reidx.run q1 q16
                                                                                          (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Semifield.toDivisionSemiring (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toSemifield (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field)))
                                                                                          (@DivisionRing.toRatAlgebra (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (@Field.toDivisionRing (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).field) (@to_charZero (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).K (q2
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))).field (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))).nf))))) (@Nat.cast Real Real.instNatCast (Nat.card (q20 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))) (@Nat.cast Real Real.instNatCast (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))))))).2)) ((@Sigma.mk (@Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) =>
                                                                                          Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun
                                                                                          (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) =>
                                                                                          Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun
                                                                                          (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                                                                                          (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) =>
                                                                                          @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type)
                                                                                          (@Sigma.fst (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun
                                                                                          (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun
                                                                                          (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit
                                                                                          fun (ρ : Unit) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type)
                                                                                          (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) =>
                                                                                          Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun
                                                                                          (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit
                                                                                          fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit (@Atlas.Chip (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i))))))) Real) (q38 (@Reidx.run (@Reidx.stage q19 q37) q47 i))) (q48 i)).1.2 (@Sigma.mk (@Sigma (@Sigma
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun
                                                                                          (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun
                                                                                          (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) =>
                                                                                          Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun
                                                                                          (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun
                                                                                          (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.fst (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) =>
                                                                                          Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun
                                                                                          (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) =>
                                                                                          Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun
                                                                                          (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                                                                                          (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk
                                                                                          (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit
                                                                                          (@Atlas.Chip (q2 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37
                                                                                          (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q7 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q9
                                                                                          (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i)))) (q17 (@Reidx.run q19 q37 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i)) (q5 (@Reidx.run q1 q16 (@Reidx.run q19 q37 (@Reidx.run (@Reidx.stage q19 q37) q47 i))))))) Real) (q38 (@Reidx.run
                                                                                          (@Reidx.stage q19 q37) q47 i))) (q48 i)).2))) := (fun (q46 : Obj.El q31) (q47 : Reidx q37.stage) (q48 : (i : ShelfModel.Sample) → Atlas.Chip (q17
                                                                                        (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i)))))) (q49 : Rep q47.stage q46 q48) => let q52 := (density z q50 q51 q46 :);
                                                                                        let q53 := (density z q51 q50 q46 :); have q56 := (@density._proof_1 qi1 z p q22 q50 q51 q46 :); let q57 := (Transfer.Prog.read
                                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ =>
                                                                                        Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 (Transfer.Prog.push
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q54 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q54 q55 q50) q51) q46) q11 q56 :); let q58 := (q57 / Cell.freq q46 :);
                                                                                        have q59 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q58 (area z) :); have q60 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q57
                                                                                        (Cell.freq q46) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q37.run
                                                                                        (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q37) q47) :); have q62 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q37.run (q47.run i)))) q61 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q37) q47) :);
                                                                                        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q37.run (q47.run i)))) q62 (Rep.reidx (Rep.reidx
                                                                                        (Rep.reidx q8 q16) q37) q47) :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q37) q47 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q37.run (q47.run i)))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q17 (q37.run (q47.run i))) q65 (@Rep.reidx _ _ _ _ _
                                                                                        (@Rep.reidx q19 _ _ _ q17 q18 q37) q47) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20
                                                                                        (q37.run (q47.run i))) q66 (Rep.reidx (Rep.reidx q21 q37) q47) :); have q68 := (@Transfer.tr_std q47.stage Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                        (nat_lit 0) _) 0) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q37.run
                                                                                        (q47.run i))) q66 (Rep.reidx (Rep.reidx q21 q37) q47) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q23
                                                                                        (q37.run (q47.run i))) q69 (Rep.reidx (Rep.reidx q24 q37) q47) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                                                        (fixed Gauge) _ Mode.canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) q70 q68 :);
                                                                                        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@berth._proof_1 qi1 z p s Mode.canon) _ q71 :); have q73 := (@Transfer.Prog.models_push q47.stage
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q54 q55 q50 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q37.run (q47.run i)))⟩, q5 (q16.run (q37.run (q47.run i)))⟩, q7
                                                                                        (q16.run (q37.run (q47.run i)))⟩, q9 (q16.run (q37.run (q47.run i)))⟩, q17 (q37.run (q47.run i))⟩, q20 (q37.run (q47.run i))⟩) (fun
                                                                                        (i : ShelfModel.Sample) => @Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i))))
                                                                                        (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run
                                                                                        (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) q67 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@berth._proof_1 qi1 z p s Mode.sep) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q70 (@Transfer.tr_std _ _ _)) :);
                                                                                        have q75 := (@Transfer.Prog.models_push q47.stage
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q54 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q54 q55 q50) q51 (fun (i : ShelfModel.Sample) => @Sigma.mk
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q37.run (q47.run i)))⟩, q5 (q16.run (q37.run (q47.run i)))⟩, q7 (q16.run (q37.run
                                                                                        (q47.run i)))⟩, q9 (q16.run (q37.run (q47.run i)))⟩, q17 (q37.run (q47.run i))⟩, q20 (q37.run (q47.run i))⟩) (@Atlas.berth (q2 (q16.run (q37.run
                                                                                        (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i))
                                                                                        (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0))) (fun
                                                                                        (i : ShelfModel.Sample) => @Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i))))
                                                                                        (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run
                                                                                        (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) q73 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                                                                        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 _ q46 _ q48 q75 q49 :); have q77 := (@Transfer.Prog.models_empty q47.stage :);
                                                                                        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q57 _ (fun
                                                                                        (i : ShelfModel.Sample) => @Atlas.len (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9
                                                                                        (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (@Atlas.berth (q2 (q16.run
                                                                                        (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run
                                                                                        (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                        (nat_lit 0) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9
                                                                                        (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run
                                                                                        (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (q48 i)) q77 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@Cell.freq._proof_1 qi1 z p q46) _ (@Transfer.Prog.models_push _ _ _ q31 _ q46 _ q48 q66 q49) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        ℝ) q11 _ (Cell.freq q46) _ (fun i => (Atlas.Chip.cell (q48 i)).b) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q58 _ (fun
                                                                                        (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run
                                                                                        (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run
                                                                                        (q47.run i))) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run
                                                                                        (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i)))
                                                                                        (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run
                                                                                        (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run
                                                                                        (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (q48 i)) ((Atlas.Chip.cell (q48 i)).b))
                                                                                        (@Transfer.Prog.models_empty q47.stage) (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        StationField) (fixed StationField) _ q4 _ (fun i => q2 (q16.run (q37.run (q47.run i)))) q77 (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q37) q47) :);
                                                                                        have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (NF.dg q4) _
                                                                                        (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q37.run (q47.run i)))).K)) q77 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q37.run (q47.run i))) q77 (Rep.reidx (Rep.reidx q21 q37) q47) :);
                                                                                        have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q22) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q84 _
                                                                                        (fun i => Nat.card (q20 (q37.run (q47.run i)))) q77 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@hnatCast._proof_1 ℝ Real.instNatCast q84) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q85 _ (fun i => Nat.cast (Nat.card
                                                                                        (q20 (q37.run (q47.run i))))) q90 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q86 _ (fun i => Nat.cast (Module.finrank ℚ (q2
                                                                                        (q16.run (q37.run (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run (q47.run i))))) q77 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q95) :);
                                                                                        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q37.run (q47.run i)))) q77 (Rep.reidx (Rep.reidx
                                                                                        (Rep.reidx q8 q16) q37) q47) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q97 :);
                                                                                        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q83 _ (fun i => Nat.cast (q7 (q16.run (q37.run (q47.run i))))) q96 q98 :);
                                                                                        have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q86 q83) _ q99 :); have q101 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q37.run (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run
                                                                                        (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run (q47.run i))))) q77 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q83 _
                                                                                        (fun i => Nat.cast (q7 (q16.run (q37.run (q47.run i))))) q101 q98 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul
                                                                                        (ent z) q83) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run
                                                                                        (q37.run (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run
                                                                                        (q37.run (q47.run i))))) q82 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q52 _ (fun (i : ShelfModel.Sample) =>
                                                                                        @HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run
                                                                                        (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i)))
                                                                                        (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run
                                                                                        (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk
                                                                                        (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run
                                                                                        (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23
                                                                                        (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (q48 i)) ((Atlas.Chip.cell (q48 i)).b)) (Nat.cast (Module.finrank ℚ (q2
                                                                                        (q16.run (q37.run (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run (q47.run i)))) * Nat.cast (q7
                                                                                        (q16.run (q37.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q104) :);
                                                                                        have q106 := (@density._proof_1 qi1 z p q22 q51 q50 q46 :); let q107 := (Transfer.Prog.read
                                                                                        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ =>
                                                                                        Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q31 (Transfer.Prog.push
                                                                                        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                                                                        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q54 (Transfer.Prog.push
                                                                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
                                                                                        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q54 q55 q51) q50) q46) q11 q106 :); let q108 := (q107 / Cell.freq q46 :);
                                                                                        have q109 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q108 (area z) :); have q110 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q107
                                                                                        (Cell.freq q46) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ q106 _ (@Transfer.Prog.models_push _ _ _ q31 _ q46 _ q48
                                                                                        (@Transfer.Prog.models_push _ _ _ q54 _ q50 _ _ (@Transfer.Prog.models_push _ _ _ q54 q55 q51 _ _ q67 q74) q72) q49) :);
                                                                                        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q107 _ (fun (i : ShelfModel.Sample) => @Atlas.len (q2 (q16.run (q37.run (q47.run i)))) (q5
                                                                                        (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run
                                                                                        (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7
                                                                                        (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run
                                                                                        (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5
                                                                                        (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run
                                                                                        (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0))
                                                                                        (q48 i)) q77 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq q46) _ (fun i => (Atlas.Chip.cell (q48 i)).b) q112 q80 :);
                                                                                        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q108 _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run
                                                                                        (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i))
                                                                                        (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run
                                                                                        (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run
                                                                                        (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (@Atlas.berth (q2 (q16.run
                                                                                        (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run
                                                                                        (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                        (nat_lit 0) _) 0)) (q48 i)) ((Atlas.Chip.cell (q48 i)).b)) q77 (Transfer.Prog.rep_read _ _ _ _ _ q110 _ q113) :);
                                                                                        have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q37.run
                                                                                        (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run
                                                                                        (q47.run i))))) q114 q103 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q53 _ (fun (i : ShelfModel.Sample) => @HDiv.hDiv ℝ ℝ ℝ _
                                                                                        (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9
                                                                                        (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (@Atlas.berth (q2 (q16.run
                                                                                        (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9 (q16.run (q37.run (q47.run i)))) (q17 (q37.run
                                                                                        (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                        (nat_lit 1) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run (q47.run i)))) (q5 (q16.run (q37.run (q47.run i)))) (q7 (q16.run (q37.run (q47.run i)))) (q9
                                                                                        (q16.run (q37.run (q47.run i)))) (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i))))) (q20 (q37.run (q47.run i))) (q23 (q37.run
                                                                                        (q47.run i))) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (q48 i)) ((Atlas.Chip.cell (q48 i)).b)) (Nat.cast (Module.finrank ℚ (q2 (q16.run
                                                                                        (q37.run (q47.run i)))).K) * Nat.cast (Nat.card (q20 (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run (q37.run (q47.run i)))) * Nat.cast (q7 (q16.run
                                                                                        (q37.run (q47.run i)))))) q105 (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q115) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@instSubHy._proof_1 ℝ Real.instSub q52 q53) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _
                                                                                        (fun i => Atlas.Chip (q17 (q37.run (q47.run i)) (q5 (q16.run (q37.run (q47.run i)))))) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :);
                                                                                        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => ℝ) q118 (@Transfer.tr_std q47.stage Type ℝ) :);
                                                                                        have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q36 _ q35 _ (fun i => q38 (q47.run i)) q119 (Rep.reidx q39 q47) :);
                                                                                        have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ q46 _ q48 q120 q49 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@ieval._proof_1 q31 q11 q35 q46) _ q121 :); (Transfer.tr_eq _ _ (delta z q50 q51 q46) (ieval q35 q46) _ _ q117 q122 :) :);
                                                                                        (@Transfer.tr_all q37.stage q31 (fun i => Atlas.Chip (q17 (q37.run i) (q5 (q16.run (q37.run i))))) (fun i => delta z q50 q51 i = ieval q35 i) (fun
                                                                                        (i : ShelfModel.Sample) => fun (x64 : Atlas.Chip (q17 (q37.run i) (q5 (q16.run (q37.run i))))) => @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _
                                                                                        (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run i))) (q5 (q16.run (q37.run i))) (q7 (q16.run (q37.run i))) (q9 (q16.run (q37.run i))) (q17
                                                                                        (q37.run i) (q5 (q16.run (q37.run i)))) (q20 (q37.run i)) (@Atlas.berth (q2 (q16.run (q37.run i))) (q5 (q16.run (q37.run i))) (q7 (q16.run (q37.run i)))
                                                                                        (q9 (q16.run (q37.run i))) (q17 (q37.run i) (q5 (q16.run (q37.run i)))) (q20 (q37.run i)) (q23 (q37.run i)) (@Gauge.mk (@OfNat.ofNat (Fin 3)
                                                                                        (nat_lit 0) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run i))) (q5 (q16.run (q37.run i))) (q7 (q16.run (q37.run i))) (q9 (q16.run (q37.run i))) (q17
                                                                                        (q37.run i) (q5 (q16.run (q37.run i)))) (q20 (q37.run i)) (q23 (q37.run i)) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) x64)
                                                                                        ((Atlas.Chip.cell x64).b)) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q37.run i))).K) * Nat.cast (Nat.card (q20 (q37.run i))) * Nat.cast (q7 (q16.run
                                                                                        (q37.run i))) * Nat.cast (q7 (q16.run (q37.run i))))) (@HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run (q37.run i))) (q5 (q16.run
                                                                                        (q37.run i))) (q7 (q16.run (q37.run i))) (q9 (q16.run (q37.run i))) (q17 (q37.run i) (q5 (q16.run (q37.run i)))) (q20 (q37.run i)) (@Atlas.berth (q2
                                                                                        (q16.run (q37.run i))) (q5 (q16.run (q37.run i))) (q7 (q16.run (q37.run i))) (q9 (q16.run (q37.run i))) (q17 (q37.run i) (q5 (q16.run (q37.run i))))
                                                                                        (q20 (q37.run i)) (q23 (q37.run i)) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (@Atlas.berth (q2 (q16.run (q37.run i))) (q5 (q16.run
                                                                                        (q37.run i))) (q7 (q16.run (q37.run i))) (q9 (q16.run (q37.run i))) (q17 (q37.run i) (q5 (q16.run (q37.run i)))) (q20 (q37.run i)) (q23 (q37.run i))
                                                                                        (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) x64) ((Atlas.Chip.cell x64).b)) (Nat.cast (Module.finrank ℚ (q2 (q16.run (q37.run i))).K) * Nat.cast
                                                                                        (Nat.card (q20 (q37.run i))) * Nat.cast (q7 (q16.run (q37.run i))) * Nat.cast (q7 (q16.run (q37.run i)))))) (q38 i x64)) q45 q124 :) :);
                                                                                        have q127 := (Transfer.tr_ex q36 _ (fun f' => ∀ (i : Obj.El q31), delta z q50 q51 i = ieval f' i) (fun (i : ShelfModel.Sample) => fun (f' : Atlas.Chip
                                                                                        (q17 i (q5 (q16.run i))) → ℝ) => ∀ (x55 : Atlas.Chip (q17 i (q5 (q16.run i)))), @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _
                                                                                        (@Atlas.len (q2 (q16.run i)) (q5 (q16.run i)) (q7 (q16.run i)) (q9 (q16.run i)) (q17 i (q5 (q16.run i))) (q20 i) (@Atlas.berth (q2 (q16.run i)) (q5
                                                                                        (q16.run i)) (q7 (q16.run i)) (q9 (q16.run i)) (q17 i (q5 (q16.run i))) (q20 i) (q23 i) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0))
                                                                                        (@Atlas.berth (q2 (q16.run i)) (q5 (q16.run i)) (q7 (q16.run i)) (q9 (q16.run i)) (q17 i (q5 (q16.run i))) (q20 i) (q23 i) (@Gauge.mk (@OfNat.ofNat
                                                                                        (Fin 3) (nat_lit 1) _) 0)) x55) ((Atlas.Chip.cell x55).b)) (Nat.cast (Module.finrank ℚ (q2 (q16.run i)).K) * Nat.cast (Nat.card (q20 i)) * Nat.cast (q7
                                                                                        (q16.run i)) * Nat.cast (q7 (q16.run i)))) (@HDiv.hDiv ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@Atlas.len (q2 (q16.run i)) (q5 (q16.run i)) (q7 (q16.run i)) (q9
                                                                                        (q16.run i)) (q17 i (q5 (q16.run i))) (q20 i) (@Atlas.berth (q2 (q16.run i)) (q5 (q16.run i)) (q7 (q16.run i)) (q9 (q16.run i)) (q17 i (q5 (q16.run i)))
                                                                                        (q20 i) (q23 i) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)) (@Atlas.berth (q2 (q16.run i)) (q5 (q16.run i)) (q7 (q16.run i)) (q9 (q16.run i))
                                                                                        (q17 i (q5 (q16.run i))) (q20 i) (q23 i) (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) x55) ((Atlas.Chip.cell x55).b)) (Nat.cast (Module.finrank ℚ
                                                                                        (q2 (q16.run i)).K) * Nat.cast (Nat.card (q20 i)) * Nat.cast (q7 (q16.run i)) * Nat.cast (q7 (q16.run i))))) (f' x55)) q34 q126 :); have q130 := (fun
                                                                                        (q128 : ShelfModel.Sample) => @q0 (q2 (q16.run q128)) (q5 (q16.run q128)) (q7 (q16.run q128)) (q9 (q16.run q128)) (q17 q128) (q20 q128) (q23 q128) :);
                                                                                        have q131 := (Transfer.finish (Native (delta z q50 q51)) _ q127 q130 :); (Transfer.doneBase q19 _ q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                        (@Transfer.tr_std q19 Type Stamp) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q134 :) :);
                                                                                        (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Stamp) s) (GermKit.U.standard Type) q22) (Native
                                                                                        (delta z q50 q51)) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q7 i) (q9 i)) q15 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                        (@Transfer.tr_std q1 Type ℝ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                        (@Transfer.tr_std q1 Type Nat.Primes) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q144 :)
                                                                                      exact Transfer.doneClose _ _ q146); clear p s hp hs debt_sep; intro capture p capture capture capture capture s); exact ⟨_,fun _ => rfl⟩) ?_ ?_
  · intro c hc
    rw [delta_sep,hc.panes,div_eq_mul_inv _ (Cell.pitch ..),
      div_eq_mul_inv _ (Cell.pitch ..),sq,sq]
    have h := z.runs_slot s
    exact (((h.mul h (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toSettings
                          let q3 := Scale.v q2.G
                          let q4 := runs z (Slot.m s q2.n)
                          have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                          let q8 := Tropic.Step.one q7
                          have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                          have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                          have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q13 := Tropic.Op.inv q7 2
                          have q14 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q8 2) (Tropic.Op.oneRow q7)
                          let q15 := slotCap z
                          let q16 := Tropic.Op.sub q7 (Slot.t s) q15
                          let q17 := Tropic.Op.sub q7 q15 q8
                          let q18 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => HPrime.log p) (Tropic.fork q7 3
                                                             (fun h => q13) fun h => q15))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q15) fun h => floorWide z) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7
                                                             (floorWide z)) (Tropic.fork q7 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q7 (Scale.v (d z)))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                            q2.bar) fun h => Scale.v q2.h) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 13 (fun h => q3) fun h => Tropic.Step.cost q7 q3))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h =>
                            1 / 2) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) fun h => q16)) (Tropic.fork q7 18 (fun h => Slot.t s) (Tropic.fork q7 19 (fun h => q4 - Slot.t s) fun h => q17)))) }
                          have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 15 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) _ _ q14
                          have q20 := Tropic.spot_intro q7 q18 2 (HPrime.log p) 19 rfl rfl
                          have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q18 16 _ 19 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q7 q18 15 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q7 (1 / 2) (HPrime.log p))
                          have q22 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                          have q23 := Tropic.spot_intro q7 q18 16 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                          have q24 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                          have q26 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                          have q28 := fun (q11 : ¬Tropic.Promo q7 true q13 (HPrime.log p)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q11)
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q23 q24) :);
                            (Tropic.Lin.finish q7 q18 true q13 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q7 _ 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 2)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))
                               (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q26) :)
                          have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                          have q32 := fun (q30 : Tropic.Good q7 false false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.of_zero _ _ true q30)
                          let q33 := Tropic.Step.two q7
                          have q34 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (Scale.v q2.u)) q15) (floorWide z)) (Scale.v (d z)))
                            (Scale.v q2.r)) (Scale.v q2.h))
                          have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                          have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                          have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
                          have q38 := Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q33 _ _ q29 q32) q37
                          have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q16 _ (@Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q15 _ (@Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _
                            (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q15))) _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) _ _
                            (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                          have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) q15 _
                            (@Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) (@Tropic.Op.subRow q7 q15 q8))) _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.rscale q7 q18 q13 _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) q8 _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) 2 1 q26))
                          have q42 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
                          have q44 := Tropic.spot_intro q7 q18 5 (Tropic.Step.cost q7 q15) 19 rfl rfl
                          have q45 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q15) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                          have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                          have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
                          have q48 := Tropic.Mag.marked _ _ _ _ _ q44 (Tropic.Mag.rightMark _ _ _ _ q47)
                          have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q48
                          have q50 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                          have q51 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q15) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                          have q52 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q50) q51
                          have q55 := Tropic.spot_intro q7 q18 18 (Slot.t s) 19 rfl rfl
                          have q57 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                          have q59 := fun (q56 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q57 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q56)
                          have q60 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q55 (Classical.byContradiction q59)
                          have q75 := Tropic.spot_intro q7 q18 6 (floorWide z) 19 rfl rfl
                          have q76 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                          have q77 := Tropic.spot_intro q7 q18 7 (Tropic.Step.cost q7 (floorWide z)) 19 rfl rfl
                          have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                          have q79 := Tropic.Mag.weak _ _ _ q33 _ _ q75 _ _ q77 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q78) q51
                          have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46))) _ q79
                          have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q80
                          have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q75 q76 q10 _ q81 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q83 := Tropic.spot_intro q7 q18 8 (Scale.v (d z)) 19 rfl rfl
                          have q84 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                          have q85 := Tropic.spot_intro q7 q18 9 (Tropic.Step.cost q7 (Scale.v (d z))) 19 rfl rfl
                          have q86 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (Scale.v (d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                          have q87 := Tropic.Mag.weak _ _ _ q33 _ _ q83 _ _ q85 (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q86) q51
                          have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q46)) _ q87
                          have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q88
                          have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q83 q84 q10 _ q89 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q93 := Tropic.spot_intro q7 q18 11 (Scale.v q2.h) 19 rfl rfl
                          have q94 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                          have q95 := Tropic.Mag.weak _ _ _ q33 _ _ q93 _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q94) q51
                          have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q45)) _ q95
                          have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q96
                          have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q93 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q10 _ q97 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                          have q100 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q99) q51
                          have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q3 _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ q3 q15 q47)) _ q100
                          have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q101
                          have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q102
                            (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q118 := fun (q116 : ¬Tropic.Good q7 true false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.sign_cover _ _ q116)
                          have q119 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) (Classical.byContradiction q118)
                          have q120 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q119 2
                          have q125 := fun (q123 : Tropic.Good q7 true true q17) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q7 q8 q15) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q15 q8) q123)
                          have q127 := fun (q114 : ¬Tropic.Promo q7 true q17 q15) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q114 :); have q121 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q115 _ q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q17 _ q41) _ q121 :);
                            (Tropic.Lin.finish q7 q18 true q17 true (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 19 3)) 2))) q122 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) q125 :)
                          have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                          have q132 := fun (q129 : Tropic.Good q7 false false q17) => have q130 := (@Iff.mpr _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q15 q8) (Tropic.Step.of_zero _ _ true q129) :);
                            (@Iff.mp (1 < q15) _ (Tropic.Op.ltNot q7 q8 q15) (And.left (gaps_slotCap z)) q130 :)
                          have q133 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q128 q132 q51
                          have q148 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (Scale.v q2.u)) q15) (floorWide z)) (Scale.v (d z)))
                            (Scale.v q2.r)) (Scale.v q2.h))
                          have q151 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                          have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ q15 _ q44
                            (@Tropic.Mag.rightMark q7 _ _ q15 q36)) _ (@Tropic.Mag.weak q7 q18 _ q33 q15 _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q50) q148))
                          have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q50 q10 _ q153 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q155 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _ q77
                            (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35))) _ (@Tropic.Mag.weak q7 q18 _ q33 _ _ q75 _ _ q77 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q78) q148))
                          have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q75 q76 q10 _ q155 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _ q85
                            (@Tropic.Mag.rightMark q7 _ _ _ q35)) _ (@Tropic.Mag.weak q7 q18 _ q33 _ _ q83 _ _ q85 (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q86) q148))
                          have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q83 q84 q10 _ q158 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _
                            (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q34)) _ (@Tropic.Mag.weak q7 q18 _ q33 _ _ q93 _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h))
                            (Tropic.Step.cmp_z _ _ _ _ q94) q148))
                          have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q93 q94 q10 _ q161 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ q3 _
                            (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ q3 _ (Tropic.Mag.leftMark _ _ _ _ q36))) _ (@Tropic.Mag.weak q7 q18 _ q33 q3 _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) _ _
                            (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q99) q148))
                          have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) q99 q10 _ q163 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                          have q166 := fun (q1 : ¬Grow q3 q4 1) => have q105 := (fun (q43 : Tropic.Cmp q7 q33 q4 q16) => have q66 := (fun (q63 : Tropic.Good q7 true false q16) => have q64 := (Tropic.Step.sign_zero _ _ q63 (@Iff.mp _ _
                            (@Tropic.Op.leSub q7 _ q15) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q64 :) :); have q68 := (fun (q53 : ¬Tropic.Promo q7 true q16 q15) =>
                            have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q53 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q54 (Tropic.Pack.spot
                            (Nat.pow 19 18)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q16 _ (@Tropic.Lin.radd q7 q18 q16 _ (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q15 _
                            (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q15))) _ q61 :); (Tropic.Lin.finish q7 q18 true q16 false (Tropic.Pack.spot (Nat.pow 19 17))
                            (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 19 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 18)))) q62 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) q66 :) :);
                            have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :); have q71 := (Tropic.Mag.weak _ _ _ q33 _ _
                            (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q69 q70 q51 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q33 q4 _
                            (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q43 (@Tropic.Step.cmp_z q7 q3 q4 q8 q1) q51) _ q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ q49 _
                            (Tropic.Mag.plus _ _ _ _ q52 _ q72) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q73
                            (@Tropic.checked q7 q18 _ 19 rfl rfl) :); have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q82) q90 :); have q92 := (Tropic.Mag.joinOut _ _ _ _ q91 (@Tropic.Mag.forceOut q7 q18 _ _ q8 _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45))) (@Tropic.checked q7 q18 _ 19 rfl rfl)) :);
                            have q104 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q98) q103 :); (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.spot (Nat.pow 19 17)) q106 :); have q111 := (fun (q108 : Tropic.Cmp q7 q33 q4 (q4 - Slot.t s)) =>
                            have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q7 q18 q3 q3 _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@runs_slot z s))
                            (@Tropic.Step.cmp_link q7 q33 q4 _ q108 (Tropic.Step.cmp_z q7 q3 q4 q8 q1))) _ (@Tropic.Mag.weak q7 q18 q3 q33 q4 _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q108
                            (Tropic.Step.cmp_z q7 q3 q4 q8 q1) (@Tropic.Mag.twoMark q7 q3)) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _
                            (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q109 (@Tropic.checked q7 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q111 :); have q140 := (fun (q113 : Tropic.Cmp q7 q33 q4 q17) => have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q33 q4 _
                            (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q17 _ (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q113 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q51) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ q49 _
                            (Tropic.Mag.plus _ _ _ _ q52 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q135
                            (@Tropic.checked q7 q18 _ 19 rfl rfl) :); have q137 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q82) q90 :); have q138 := (Tropic.Mag.joinOut _ _ _ _ q137 (@Tropic.Mag.forceOut q7 q18 _ _ q8 _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45))) (@Tropic.checked q7 q18 _ 19 rfl rfl)) :);
                            have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q98) q103 :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q140 :); have q147 := (fun (q39 : ¬Tropic.Cmp q7 q33 q4 q13) => have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) q39 :); have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 19 20)) q141 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 19)) q112 _ q144 :); (Tropic.Lin.finish q7 q18 false q4 false (Tropic.Pack.spot (Nat.pow 19 1))
                            (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17))
                            (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot
                            (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot
                            (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                            (Tropic.Pack.spot (Nat.pow 19 0)) 1)))))) (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.times
                            (Tropic.Pack.spot (Nat.pow 19 3)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q145) 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) (Classical.byContradiction q147) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q148 :); have q150 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.weak q7 q18 _ q33 q13 _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) _ _ q20 q29 q32 (@Tropic.Mag.twoMark q7 _)) _ q149 :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q38 _ q150) q151 :); have q157 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q152 q154) q156 :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q157 q159) (@Tropic.Mag.forceOut q7 q18 _ _ q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _
                            (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5)
                            (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34))) (@Tropic.checked q7 q18 _ 19 rfl rfl)) :); have q165 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q160 q162) q164 :); (Tropic.Mag.finish _ _ q165 :)
                          exact Classical.byContradiction q166)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := z.toSettings
                                                                      let q3 := Scale.v q2.G
                                                                      let q4 := runs z (Slot.m s q2.n)
                                                                      have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                      let q8 := Tropic.Step.one q7
                                                                      have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                      have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q13 := Tropic.Op.inv q7 2
                                                                      have q14 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q8 2) (Tropic.Op.oneRow q7)
                                                                      let q15 := slotCap z
                                                                      let q16 := Tropic.Op.sub q7 (Slot.t s) q15
                                                                      let q17 := Tropic.Op.sub q7 q15 q8
                                                                      let q18 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2
                                                                                                         (fun h => HPrime.log p) (Tropic.fork q7 3 (fun h => q13) fun h => q15))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h =>
                                                                                                         Tropic.Step.cost q7 q15) fun h => floorWide z) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (floorWide z)) (Tropic.fork q7 8
                                                                                                         (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q7 (Scale.v (d z)))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10
                                                                        (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 13 (fun h => q3) fun h =>
                                                                        Tropic.Step.cost q7 q3))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => 1 / 2) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) fun h => q16))
                                                                        (Tropic.fork q7 18 (fun h => Slot.t s) (Tropic.fork q7 19 (fun h => q4 - Slot.t s) fun h => q17)))) }
                                                                      have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 15 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) _ _ q14
                                                                      have q20 := Tropic.spot_intro q7 q18 2 (HPrime.log p) 19 rfl rfl
                                                                      have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q18 16 _ 19 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q7 q18 15 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q7 (1 / 2)
                                                                        (HPrime.log p))
                                                                      have q22 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                                                                      have q23 := Tropic.spot_intro q7 q18 16 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                                                      have q24 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                      have q26 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                      have q28 := fun (q11 : ¬Tropic.Promo q7 true q13 (HPrime.log p)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q23 q24) :);
                                                                        (Tropic.Lin.finish q7 q18 true q13 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q7 _ 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1)))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q26) :)
                                                                      have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                                                                      have q32 := fun (q30 : Tropic.Good q7 false false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.of_zero _ _ true q30)
                                                                      let q33 := Tropic.Step.two q7
                                                                      have q34 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3
                                                                        (Scale.v q2.u)) q15) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                      have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                                                      have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                      have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
                                                                      have q38 := Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp)
                                                                        (Tropic.Step.cmp_link _ q33 _ _ q29 q32) q37
                                                                      have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q16 _ (@Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q15 _
                                                                        (@Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q15))) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                                        (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl)
                                                                        (@Tropic.Op.subRow q7 q4 _)))
                                                                      have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q8 _
                                                                        (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) q15 _ (@Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) (@Tropic.Op.subRow q7 q15 q8))) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                                        (@Tropic.Lin.rscale q7 q18 q13 _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) 2 1 q26))
                                                                      have q42 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
                                                                      have q44 := Tropic.spot_intro q7 q18 5 (Tropic.Step.cost q7 q15) 19 rfl rfl
                                                                      have q45 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q15) (floorWide z)) (Scale.v
                                                                        (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                      have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                                                      have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
                                                                      have q48 := Tropic.Mag.marked _ _ _ _ _ q44 (Tropic.Mag.rightMark _ _ _ _ q47)
                                                                      have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q48
                                                                      have q50 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                      have q51 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q15) (floorWide z)) (Scale.v
                                                                        (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                      have q52 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q50) q51
                                                                      have q55 := Tropic.spot_intro q7 q18 18 (Slot.t s) 19 rfl rfl
                                                                      have q57 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                                                      have q59 := fun (q56 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q57 (Slot.t_pos s)
                                                                        (Tropic.Step.sign_cover _ _ q56)
                                                                      have q60 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q55 (Classical.byContradiction q59)
                                                                      have q75 := Tropic.spot_intro q7 q18 6 (floorWide z) 19 rfl rfl
                                                                      have q76 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                      have q77 := Tropic.spot_intro q7 q18 7 (Tropic.Step.cost q7 (floorWide z)) 19 rfl rfl
                                                                      have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                      have q79 := Tropic.Mag.weak _ _ _ q33 _ _ q75 _ _ q77 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q78) q51
                                                                      have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 7 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _
                                                                        (Tropic.Mag.leftMark _ _ _ _ q46))) _ q79
                                                                      have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q80
                                                                      have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q75 q76 q10 _ q81 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q83 := Tropic.spot_intro q7 q18 8 (Scale.v (d z)) 19 rfl rfl
                                                                      have q84 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                      have q85 := Tropic.spot_intro q7 q18 9 (Tropic.Step.cost q7 (Scale.v (d z))) 19 rfl rfl
                                                                      have q86 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (Scale.v (d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                      have q87 := Tropic.Mag.weak _ _ _ q33 _ _ q83 _ _ q85 (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q86) q51
                                                                      have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q46)) _ q87
                                                                      have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q88
                                                                      have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q83 q84 q10 _ q89 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q93 := Tropic.spot_intro q7 q18 11 (Scale.v q2.h) 19 rfl rfl
                                                                      have q94 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                      have q95 := Tropic.Mag.weak _ _ _ q33 _ _ q93 _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q94) q51
                                                                      have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q45)) _ q95
                                                                      have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q96
                                                                      have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q93 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q10 _ q97
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                      have q100 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q3)
                                                                        (Tropic.Step.cmp_z _ _ _ _ q99) q51
                                                                      have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q3 _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ q3 q15 q47)) _ q100
                                                                      have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _ q101
                                                                      have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                        (@And.right _ _ (@And.right _ _ q5))) q10 _ q102 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q118 := fun (q116 : ¬Tropic.Good q7 true false q13) => Tropic.Op.scalePos _ _ _ _ q26 (Tropic.Step.sign_cover _ _ q116)
                                                                      have q119 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) (Classical.byContradiction q118)
                                                                      have q120 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q119 2
                                                                      have q125 := fun (q123 : Tropic.Good q7 true true q17) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q7 q8 q15) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _
                                                                        (@Tropic.Op.leSub q7 q15 q8) q123)
                                                                      have q127 := fun (q114 : ¬Tropic.Promo q7 true q17 q15) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q114 :);
                                                                        have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q115 _ q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (@Tropic.Lin.ofZero q7 q18 _ q17 _ q41) _ q121 :);
                                                                        (Tropic.Lin.finish q7 q18 true q17 true (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                           (Nat.pow 19 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2))) q122 0
                                                                           (@Tropic.checked q7 q18 _ 19 rfl rfl) q125 :)
                                                                      have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                                                      have q132 := fun (q129 : Tropic.Good q7 false false q17) => have q130 := (@Iff.mpr _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q15 q8)
                                                                        (Tropic.Step.of_zero _ _ true q129) :); (@Iff.mp (1 < q15) _ (Tropic.Op.ltNot q7 q8 q15) (And.left (gaps_slotCap z)) q130 :)
                                                                      have q133 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q128 q132 q51
                                                                      have q148 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3
                                                                        (Scale.v q2.u)) q15) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                      have q151 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                                                                      have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _
                                                                        (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ q15 _ q44 (@Tropic.Mag.rightMark q7 _ _ q15 q36)) _ (@Tropic.Mag.weak q7 q18 _ q33 q15 _
                                                                        (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q50) q148))
                                                                      have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q50 q10 _ q153
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q155 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _
                                                                        (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _ q77 (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35))) _
                                                                        (@Tropic.Mag.weak q7 q18 _ q33 _ _ q75 _ _ q77 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q78) q148))
                                                                      have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q75 q76 q10 _ q155 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _
                                                                        (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _ q85 (@Tropic.Mag.rightMark q7 _ _ _ q35)) _ (@Tropic.Mag.weak q7 q18 _ q33 _ _ q83 _ _ q85
                                                                        (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q86) q148))
                                                                      have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q83 q84 q10 _ q158 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _
                                                                        (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q34)) _
                                                                        (@Tropic.Mag.weak q7 q18 _ q33 _ _ q93 _ _ (@Tropic.spot_intro q7 q18 12 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q94) q148))
                                                                      have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ q93 q94 q10 _ q161 (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl))) _
                                                                        (@Tropic.Mag.plus q7 q18 _ _ (@Tropic.Mag.marked q7 q18 _ q3 _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ q3 _
                                                                        (Tropic.Mag.leftMark _ _ _ _ q36))) _ (@Tropic.Mag.weak q7 q18 _ q33 q3 _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 14 _ 19 rfl rfl)
                                                                        (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q99) q148))
                                                                      have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 13 q3 19 rfl rfl) q99 q10 _ q163
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl)
                                                                      have q166 := fun (q1 : ¬Grow q3 q4 1) => have q105 := (fun (q43 : Tropic.Cmp q7 q33 q4 q16) => have q66 := (fun (q63 : Tropic.Good q7 true false q16) =>
                                                                        have q64 := (Tropic.Step.sign_zero _ _ q63 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q15) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q43
                                                                        (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q64 :) :); have q68 := (fun (q53 : ¬Tropic.Promo q7 true q16 q15) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                        (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q53 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q54 (Tropic.Pack.spot
                                                                        (Nat.pow 19 18)) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q16 _ (@Tropic.Lin.radd q7 q18 q16 _
                                                                        (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 18 _ 19 rfl rfl)
                                                                        (@Tropic.Op.subRow q7 _ q15))) _ q61 :); (Tropic.Lin.finish q7 q18 true q16 false (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl)
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 19 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 18)))) q62 0
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :);
                                                                        have q70 := (Tropic.Step.cmp_link _ _ _ _ q43 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :); have q71 := (Tropic.Mag.weak _ _ _ q33 _ _
                                                                        (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 19 rfl rfl) q69 q70 q51 :); have q72 := (Tropic.Mag.plus _ _ _ _
                                                                        (@Tropic.Mag.weak q7 q18 _ q33 q4 _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q16 _ (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q43
                                                                        (@Tropic.Step.cmp_z q7 q3 q4 q8 q1) q51) _ q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q52 _ q72) :);
                                                                        have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q73
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl) :); have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q82) q90 :);
                                                                        have q92 := (Tropic.Mag.joinOut _ _ _ _ q91 (@Tropic.Mag.forceOut q7 q18 _ _ q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _
                                                                        (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)))
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl)) :); have q104 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q98) q103 :); (Tropic.Mag.finish _ _ q104 :) :);
                                                                        have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 17 q16 19 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q42
                                                                        (Tropic.Pack.spot (Nat.pow 19 17)) q106 :); have q111 := (fun (q108 : Tropic.Cmp q7 q33 q4 (q4 - Slot.t s)) => have q109 := (Tropic.Mag.plus _ _ _ _
                                                                        (@Tropic.Mag.strong q7 q18 q3 q3 _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                        (@runs_slot z s)) (@Tropic.Step.cmp_link q7 q33 q4 _ q108 (Tropic.Step.cmp_z q7 q3 q4 q8 q1))) _ (@Tropic.Mag.weak q7 q18 q3 q33 q4 _
                                                                        (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q108 (Tropic.Step.cmp_z q7 q3 q4 q8 q1) (@Tropic.Mag.twoMark q7 q3)) :);
                                                                        have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q109
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                        (@Tropic.spot_intro q7 q18 19 _ 19 rfl rfl) q111 :); have q140 := (fun (q113 : Tropic.Cmp q7 q33 q4 q17) => have q134 := (Tropic.Mag.plus _ _ _ _
                                                                        (@Tropic.Mag.weak q7 q18 _ q33 q4 _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q17 _ (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q113
                                                                        (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q51) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q52 _ q134) :);
                                                                        have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ q135
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl) :); have q137 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q82) q90 :);
                                                                        have q138 := (Tropic.Mag.joinOut _ _ _ _ q137 (@Tropic.Mag.forceOut q7 q18 _ _ q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _
                                                                        (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)))
                                                                        (@Tropic.checked q7 q18 _ 19 rfl rfl)) :); have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q98) q103 :); (Tropic.Mag.finish _ _ q139 :) :);
                                                                        have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 20 q17 19 rfl rfl) q140 :); have q147 := (fun (q39 : ¬Tropic.Cmp q7 q33 q4 q13) =>
                                                                        have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) q39 :); have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                        (Nat.pow 19 3)) q142 2 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 20)) q141 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _
                                                                        (Tropic.Pack.spot (Nat.pow 19 19)) q112 _ q144 :); (Tropic.Lin.finish q7 q18 false q4 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl)
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17))
                                                                        (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))))))
                                                                        (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.times
                                                                        (Tropic.Pack.spot (Nat.pow 19 3)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q145) 0 (@Tropic.checked q7 q18 _ 19 rfl rfl) (Tropic.Step.cmp_z q7 q3 q4 q8 q1) :) :);
                                                                        have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) (Classical.byContradiction q147)
                                                                        (Tropic.Step.cmp_z q7 q3 q4 q8 q1) q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q33 q13 _
                                                                        (Tropic.spot_intro q7 q18 3 q13 19 rfl rfl) _ _ q20 q29 q32 (@Tropic.Mag.twoMark q7 _)) _ q149 :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q38 _ q150) q151 :);
                                                                        have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q154) q156 :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q157 q159)
                                                                        (@Tropic.Mag.forceOut q7 q18 _ _ q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q9 q10 _
                                                                        (@Tropic.Mag.weak q7 q18 _ _ _ _ (@Tropic.spot_intro q7 q18 10 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q18 0 q8 19 rfl rfl) (And.left q5)
                                                                        (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34))) (@Tropic.checked q7 q18 _ 19 rfl rfl)) :);
                                                                        have q165 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q162) q164 :); (Tropic.Mag.finish _ _ q165 :)
                                                                      exact Classical.byContradiction q166))).mul_left (by 
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toSettings
                                                        let q3 := z.k
                                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q5 := NF.diff q3 p / 2
                                                        have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                        let q9 := Tropic.Step.one q8
                                                        have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (d z)) q2.bar q9) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                        have q11 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q9 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                        let q13 := Tropic.Step.two q8
                                                        let q14 := Tropic.Op.sub q8 (NF.diff q3 p) (NF.rd q3)
                                                        let q15 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h =>
                                                                                           NF.rd q3) fun h => q14)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => slotCap z) fun h => Tropic.Step.cost q8 (slotCap z)) (Tropic.fork q8 6
                                                                                           (fun h => floorWide z) fun h => Tropic.Step.cost q8 (floorWide z)))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => Scale.v (d z))
                                                          fun h => Tropic.Step.cost q8 (Scale.v (d z))) (Tropic.fork q8 10 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8
                                                          (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 (Scale.v q2.G)) fun h => NF.diff q3 p))) }
                                                        have q16 := Tropic.spot_intro q8 q15 15 (NF.diff q3 p) 11 rfl rfl
                                                        have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) _ _ q16 (Tropic.Op.subRow q8 (NF.diff q3 p)
                                                          (NF.rd q3))
                                                        have q18 := Tropic.Lin.ofGood _ _ true q14 false _ _ q16 (NF.diff_nonneg q3 p)
                                                        have q24 := Tropic.Op.flipMul q8 (NF.diff q3 p) (Tropic.Op.inv q8 2) q5 (Tropic.Op.divRow q8 (NF.diff q3 p) 2)
                                                        have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                        have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) _ _ q16 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q24 q25)
                                                        have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q8 q15 _ q17)
                                                        have q30 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q2.G)
                                                          (Scale.v q2.u)) (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                        have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                        have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                                        have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                                        have q37 := Tropic.spot_intro q8 q15 4 (slotCap z) 11 rfl rfl
                                                        have q38 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) (slotCap z) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                        have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl))) _ (@Tropic.Mag.plus q8 q15 _ _
                                                          (@Tropic.Mag.marked q8 q15 _ _ _ (@Tropic.spot_intro q8 q15 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q32)) _ (@Tropic.Mag.weak q8 q15 _ q13 _ _ q37 _ _
                                                          (@Tropic.spot_intro q8 q15 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb q8 _) (@Tropic.Step.cmp_z q8 _ _ q9 q38) (@Tropic.Mag.twoMark q8 _)))
                                                        have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ q37 q38 q11 _ q39 (@Tropic.checked q8 q15 _ 11 rfl rfl)
                                                        have q41 := Tropic.spot_intro q8 q15 6 (floorWide z) 11 rfl rfl
                                                        have q42 := @Iff.mp _ (¬Tropic.Cmp q8 (slotCap z) (floorWide z) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                        have q43 := Tropic.spot_intro q8 q15 7 (Tropic.Step.cost q8 (floorWide z)) 11 rfl rfl
                                                        have q44 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) (floorWide z) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                        have q45 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q2.G) (Scale.v q2.u))
                                                          (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                        have q46 := Tropic.Mag.weak _ _ _ q13 _ _ q41 _ _ q43 (Tropic.Step.cost_lb q8 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q44) q45
                                                        have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q15 _ _ _ (@Tropic.spot_intro q8 q15 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q31))) _ q46
                                                        have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl))) _ q47
                                                        have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ q41 q42 q11 _ q48 (@Tropic.checked q8 q15 _ 11 rfl rfl)
                                                        have q51 := Tropic.spot_intro q8 q15 8 (Scale.v (d z)) 11 rfl rfl
                                                        have q52 := @Iff.mp _ (¬Tropic.Cmp q8 (floorWide z) (Scale.v (d z)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                        have q53 := Tropic.spot_intro q8 q15 9 (Tropic.Step.cost q8 (Scale.v (d z))) 11 rfl rfl
                                                        have q54 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) (Scale.v (d z)) q9) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                        have q55 := Tropic.Mag.weak _ _ _ q13 _ _ q51 _ _ q53 (Tropic.Step.cost_lb q8 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q54) q45
                                                        have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q15 _ _ _ (@Tropic.spot_intro q8 q15 9 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q31)) _ q55
                                                        have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl))) _ q56
                                                        have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ q51 q52 q11 _ q57 (@Tropic.checked q8 q15 _ 11 rfl rfl)
                                                        have q60 := Tropic.spot_intro q8 q15 11 (Scale.v q2.h) 11 rfl rfl
                                                        have q61 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.r) (Scale.v q2.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                                                        have q62 := Tropic.Mag.weak _ _ _ q13 _ _ q60 _ _ (@Tropic.spot_intro q8 q15 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q8 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q61) q45
                                                        have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q15 _ _ _ (@Tropic.spot_intro q8 q15 12 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q30)) _ q62
                                                        have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl))) _ q63
                                                        have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ q60 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))) q11 _ q64
                                                          (@Tropic.checked q8 q15 _ 11 rfl rfl)
                                                        have q66 := Tropic.spot_intro q8 q15 13 (Scale.v q2.G) 11 rfl rfl
                                                        have q67 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.h) (Scale.v q2.G) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                                                        have q68 := Tropic.Mag.weak _ _ _ q13 _ _ q66 _ _ (@Tropic.spot_intro q8 q15 14 _ 11 rfl rfl) (Tropic.Step.cost_lb q8 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q45
                                                        have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q15 _ _ _ (@Tropic.spot_intro q8 q15 14 _ 11 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q32))) _ q68
                                                        have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl))) _ q69
                                                        have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ q66 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q11 _ q70
                                                          (@Tropic.checked q8 q15 _ 11 rfl rfl)
                                                        have q89 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                        have q94 := fun (q1 : ¬Grow (Scale.v q2.G) q5 1) => have q73 := (fun (q28 : Tropic.Cmp q8 q13 q5 (NF.rd q3)) => have q29 := (Tropic.Step.cmp_link _ _ _ _ q28 (Tropic.Step.cmp_z q8
                                                          (Scale.v q2.G) q5 q9 q1) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl)
                                                          (mod_rd z) q29 q33 :); have q35 := (Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q8 q15 _ q13 q5 _ (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2
                                                          (NF.rd q3) 11 rfl rfl) q28 (Tropic.Step.cmp_z q8 (Scale.v q2.G) q5 q9 q1) (@Tropic.Mag.twoMark q8 _)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) q1 q11 _ q35 (@Tropic.checked q8 q15 _ 11 rfl rfl) :);
                                                          have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q40) q49 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q58)
                                                          (@Tropic.Mag.forceOut q8 q15 _ _ q9 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 10 _ 11 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q8 q15 _ _ _ _
                                                          (@Tropic.spot_intro q8 q15 10 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q8 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q30))) (@Tropic.checked q8 q15 _ 11 rfl rfl)) :); have q72 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q65) q71 :);
                                                          (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) q73 :); have q79 := (fun
                                                          (q23 : ¬Tropic.Cmp q8 q13 q5 q14) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 3 q14 11 rfl rfl) q23 :); have q76 := (Tropic.Lin.plus _ _ _ _
                                                          (Tropic.Pack.spot (Nat.pow 11 2)) q74 (Tropic.Pack.spot (Nat.pow 11 3)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q27) _ q76 :);
                                                          (Tropic.Lin.finish q8 q15 false q5 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 15)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) q77 1 (@Tropic.checked q8 q15 _ 11 rfl rfl) (Tropic.Step.cmp_z q8 (Scale.v q2.G) q5 q9 q1) :) :); have q82 := (fun
                                                          (q22 : Tropic.Good q8 true false q14) => have q80 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ _) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q79) (Tropic.Step.cmp_z q8 (Scale.v q2.G) q5 q9 q1) q80 :) :); have q84 := (fun (q12 : ¬Tropic.Cmp q8 q13 q14 (NF.rd q3)) =>
                                                          have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) q12 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                          (Nat.pow 11 15)) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q17) _ q20 :);
                                                          (Tropic.Lin.finish q8 q15 true q14 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q8 _ 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 15))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q21 0 (@Tropic.checked q8 q15 _ 11 rfl rfl) q82 :) :); have q85 := (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q79) (Tropic.Step.cmp_z q8 (Scale.v q2.G) q5 q9 q1) :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q85 :);
                                                          have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) (mod_rd z) q86 q33 :);
                                                          have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q8 q15 _ _ (@Tropic.Mag.weak q8 q15 _ q13 q5 _ (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) q14 _
                                                          (Tropic.spot_intro q8 q15 3 q14 11 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_z q8 (Scale.v q2.G) q5 q9 q1) q45) _ (@Tropic.Mag.weak q8 q15 _ q13 q14 _
                                                          (Tropic.spot_intro q8 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 (NF.rd q3) 11 rfl rfl) (Classical.byContradiction q84) q85 q45)) :);
                                                          have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q5 11 rfl rfl) q1 q11 _ q88 q89 :);
                                                          have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q40) q49 :); have q92 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q58)
                                                          (@Tropic.Mag.forceOut q8 q15 _ _ q9 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 10 _ 11 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q8 q15 _ _ _ _
                                                          (@Tropic.spot_intro q8 q15 10 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 0 q9 11 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q8 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q30))) (@Tropic.checked q8 q15 _ 11 rfl rfl)) :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q65) q71 :);
                                                          (Tropic.Mag.finish _ _ q93 :)
                                                        exact Classical.byContradiction q94))).mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              rename_i qi1
                                                                                                              let q2 := z.toSettings
                                                                                                              let q3 := Scale.v q2.G
                                                                                                              let q4 := Cell.pitch c s
                                                                                                              have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                              let q8 := Tropic.Step.one q7
                                                                                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                                              have q10 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q8 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                              let q12 := Tropic.Step.zero q7
                                                                                                              have q13 := Tropic.Step.inv_good q7 q4 (q4⁻¹) rfl false false
                                                                                                              have q17 := fun (q11 : Tropic.Good q7 false false q4) => have q14 := (Tropic.Step.of_zero q7 (q4⁻¹) true (Iff.mpr q13 q11) :);
                                                                                                                have q15 := (Iff.mp (Tropic.Step.inv_good q7 q4 (q4⁻¹) rfl true true) q14 :);
                                                                                                                (@Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q12 q4) (@Cell.pitch_pos qi1 z p c s) q15 :)
                                                                                                              let q18 := HB.a (Slot.I s)
                                                                                                              let q19 := (Slot.a s)⁻¹
                                                                                                              let q20 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0
                                                                                                                                                 (fun h => q8) fun h => q4⁻¹) (Tropic.fork q7 2 (fun h => q4) fun h => q18)) (Tropic.fork q7 5
                                                                                                                                                 (Tropic.fork q7 4 (fun h => q19) fun h => Tropic.Step.cost q7 (slotCap z)) (Tropic.fork q7 6
                                                                                                                                                 (fun h => slotCap z) (Tropic.fork q7 7 (fun h => floorWide z) fun h => Tropic.Step.cost q7
                                                                                                                                                 (floorWide z))))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Scale.v
                                                                                                                (d z)) fun h => Tropic.Step.cost q7 (Scale.v (d z))) (Tropic.fork q7 11 (fun h => q2.bar) fun h => Scale.v q2.h))
                                                                                                                (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) fun h => q3) (Tropic.fork q7 15 (fun h =>
                                                                                                                Tropic.Step.cost q7 q3) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q4 q18) fun h => Tropic.Op.sub q7 q19 (slotCap z))))) }
                                                                                                              have q21 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 (q4⁻¹) 15 rfl rfl)
                                                                                                                (@Eq.refl (Obj.El (fixed ℝ)) (q4⁻¹)) q17
                                                                                                              let q22 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 (slotCap z))
                                                                                                                (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                                                                              have q23 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q21)
                                                                                                              have q28 := fun (q24 : Tropic.Good q7 false false q18) => have q25 := (Iff.mpr
                                                                                                                (Tropic.Step.inv_good q7 q18 q19 rfl false false) q24 :); have q26 := (Iff.mp (Tropic.Step.inv_good q7 q18 q19 rfl true true)
                                                                                                                (Tropic.Step.of_zero q7 q19 true q25) :);
                                                                                                                (@Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s)) q26 :)
                                                                                                              have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) rfl q28
                                                                                                              have q30 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.ofUnit _ _ q22 _ q29)
                                                                                                              have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _
                                                                                                                (@Tropic.spot_intro q7 _ 0 q8 15 rfl rfl))) _ q30
                                                                                                              have q32 := Tropic.spot_intro q7 q20 5 (Tropic.Step.cost q7 (slotCap z)) 15 rfl rfl
                                                                                                              have q33 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.leftMark q7 q22 _ _
                                                                                                                (@Tropic.Mag.rootMark q7 q22)))
                                                                                                              have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                                                                              have q35 := Tropic.spot_intro q7 q20 6 (slotCap z) 15 rfl rfl
                                                                                                              have q36 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (slotCap z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                (@gaps_slotCap z)))
                                                                                                              let q37 := Tropic.Step.two q7
                                                                                                              have q38 := Tropic.Mag.weak _ _ _ q37 _ _ q35 _ _ q32 (Tropic.Step.cost_lb q7 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                                                (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q32 q34) _ q38
                                                                                                              have q41 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _
                                                                                                                (@Tropic.spot_intro q7 q20 16 _ 15 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) q4 _
                                                                                                                (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q18)))
                                                                                                              have q45 := fun (q43 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q18)) => Iff.mp (Tropic.Op.ltNot q7 q18 q4) (And.left
                                                                                                                (@Cell.Lit.pitch qi1 _ _ _ _ hc hs)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q18) (@Tropic.Step.sign_cover q7 _ q43))
                                                                                                              have q46 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q20 16 _ 15 rfl rfl) (Classical.byContradiction q45)
                                                                                                              have q49 := fun (q40 : ¬Tropic.Cmp q7 q37 q18 q4) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl) q40 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 2))) q42 (Tropic.Pack.spot (Nat.pow 15 16)) q46 :);
                                                                                                                (Tropic.Lin.finish q7 q20 true q18 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot
                                                                                                                   (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0
                                                                                                                   (@Tropic.checked q7 q20 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s))) :)
                                                                                                              have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 3 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q4 15 rfl rfl)
                                                                                                                (Classical.byContradiction q49) q28 (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q52 := Tropic.spot_intro q7 q20 17 (Tropic.Op.sub q7 q19 (slotCap z)) 15 rfl rfl
                                                                                                              have q53 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q19 (slotCap z))) (Tropic.Op.leSub q7 q19 (slotCap z)) (And.left
                                                                                                                (@And.right _ _ hs))
                                                                                                              have q58 := fun (q56 : Tropic.Good q7 true true q19) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18)
                                                                                                                (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q18 q19 rfl true true) q56)
                                                                                                              have q60 := fun (q51 : ¬Tropic.Promo q7 true q19 (slotCap z)) => have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q51) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 17))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q52 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                (@Tropic.Lin.ofZero q7 q20 _ q19 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 15 rfl rfl) _ _ q35 q19 _
                                                                                                                (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) (@Tropic.Op.subRow q7 q19 _))) _ q54 :);
                                                                                                                (Tropic.Lin.finish q7 q20 true q19 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) q55 0 (@Tropic.checked q7 q20 _ 15 rfl rfl) q58 :)
                                                                                                              have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                                                                                                              have q64 := fun (q62 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18)
                                                                                                                (Tropic.Op.ltNot q7 q12 q18) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q18 q19 rfl true true)
                                                                                                                (@Tropic.Step.of_zero q7 q19 _ q62))
                                                                                                              have q65 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 4 q19 15 rfl rfl) _ _ q35 q61 q64 (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q66 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q50 _ q65)
                                                                                                              have q67 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 4)))))))) 15 rfl rfl
                                                                                                              have q69 := Tropic.spot_intro q7 q20 7 (floorWide z) 15 rfl rfl
                                                                                                              have q70 := @Iff.mp _ (¬Tropic.Cmp q7 (slotCap z) (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                (@gaps_slotCap z)))
                                                                                                              have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl)
                                                                                                              have q72 := Tropic.spot_intro q7 q20 8 (Tropic.Step.cost q7 (floorWide z)) 15 rfl rfl
                                                                                                              have q73 := Tropic.Mag.marked _ _ _ _ _ q72 (@Tropic.Mag.rightMark q7 q22 _ _ q33)
                                                                                                              have q74 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                (@gaps_floorWide z)))
                                                                                                              have q75 := Tropic.Mag.weak _ _ _ q37 _ _ q69 _ _ q72 (Tropic.Step.cost_lb q7 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                                                                                (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                                                                              have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q69 q70 q10 _ q76
                                                                                                                (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                              have q78 := Tropic.spot_intro q7 q20 9 (Scale.v (d z)) 15 rfl rfl
                                                                                                              have q79 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                (@gaps_floorWide z)))
                                                                                                              have q80 := Tropic.spot_intro q7 q20 10 (Tropic.Step.cost q7 (Scale.v (d z))) 15 rfl rfl
                                                                                                              have q81 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.leftMark q7 q22 _ _
                                                                                                                (@Tropic.Mag.rootMark q7 q22)))
                                                                                                              have q82 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) (Scale.v (d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                                              have q83 := Tropic.Mag.weak _ _ _ q37 _ _ q78 _ _ q80 (Tropic.Step.cost_lb q7 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q82)
                                                                                                                (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q80 q81) _ q83
                                                                                                              have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ q84
                                                                                                              have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q78 q79 q10 _ q85
                                                                                                                (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                              have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 11 q2.bar 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q7 q22 _ _
                                                                                                                (@Tropic.Mag.leftMark q7 q22 _ _ (@Tropic.Mag.rootMark q7 q22)))
                                                                                                              have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q7 q20 11 q2.bar 15 rfl rfl) q9 q10 _ q88 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                              have q90 := Tropic.spot_intro q7 q20 12 (Scale.v q2.h) 15 rfl rfl
                                                                                                              have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 13 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q22 _ _
                                                                                                                (@Tropic.Mag.rootMark q7 q22))
                                                                                                              have q92 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                                                              have q93 := Tropic.Mag.weak _ _ _ q37 _ _ q90 _ _ (@Tropic.spot_intro q7 q20 13 _ 15 rfl rfl) (Tropic.Step.cost_lb q7
                                                                                                                (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                                                                                              have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _)
                                                                                                                (@And.left _ _ (@And.right _ _ q5))) q10 _ q94 (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                              have q97 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                                                                              have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 15 _ 15 rfl rfl) q97
                                                                                                              have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                                                              have q100 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q20 14 q3 15 rfl rfl) _ _
                                                                                                                (@Tropic.spot_intro q7 q20 15 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q99)
                                                                                                                (Tropic.Mag.twoMark q7 q22)
                                                                                                              have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q71) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
                                                                                                              have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q7 q20 14 q3 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q10 _ q101
                                                                                                                (@Tropic.checked q7 q20 _ 15 rfl rfl)
                                                                                                              have q104 := fun (q1 : ¬Grow q3 q4⁻¹ 1) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q7 q20 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 (q4⁻¹) 15 rfl rfl) q1 q10 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q31 _ q66) q67 :); have q87 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q77) q86 :);
                                                                                                                have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) q95 :);
                                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) :)
                                                                                                              exact Classical.byContradiction q104)))
  · intro c hc
    rw [delta_sep,Cell.panes_off hc,runs_zero]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := NF.diff z.k p / 2 * 0 ^ 2
     let q4 := q3 / Cell.pitch c s
     let q5 := q4 - 0
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     have q8 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q5) (Tropic.fork q7 1 (fun h => Tropic.Step.zero q7) fun h => q4) }) 0 q5 7 rfl rfl
     have q9 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q5) (Tropic.fork q7 1 (fun h => Tropic.Step.zero q7) fun h => q4) }) 1 (Tropic.Step.zero q7) 7 rfl rfl
     have q10 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q5) (Tropic.fork q7 1 (fun h => Tropic.Step.zero q7) fun h => q4) }) 2 q4 7 rfl rfl
     have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q7 q4 (Tropic.Step.zero q7))
     have q12 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q11)
     have q13 := Tropic.Step.prod_left q7 q3 (Tropic.Op.inv q7 (Cell.pitch c s)) q4 (Tropic.Op.divRow q7 q3 (Cell.pitch c s)) (@Tropic.Step.prod_right q7 _ _ q3 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 _ _ 1 rfl) rfl))
     have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q9 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ false q5 true _ _ q10 q13)
     let q16 := Tropic.Step.one q7
     have q18 := And.right (And.right (Settings.gaps z.toSettings))
     have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (d z)) z.bar q16) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
     have q20 := Tropic.Step.cmp_link q7 (Scale.v z.r) z.bar q16 (And.left (And.right q18)) (Tropic.Step.cmp_z _ _ _ _ q19)
     have q23 := fun (q1 : ¬AlmostEq (Scale.v z.G) q4 0) => have q17 := (fun (q15 : ¬Tropic.Cmp q7 (Scale.v z.G) q16 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q17) q20 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q14) 0 (@Tropic.checked q7 _ _ 7 rfl rfl) q21 :)
     exact Classical.byContradiction q23)


end Params
end OAI.NumberTheory.RankCircuits.Square
