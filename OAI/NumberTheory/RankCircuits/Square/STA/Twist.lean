-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

variable {e : ℤˢ}

private theorem twist_nonneg (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) (h0 : 0 ≤ e) :
    (z.slot s x M).Budget z.u (z.slot s (x + z.fare p e) (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕˢ, e = i := by (suffices q0 : ∀ {x13 : ℤ}, (@LE.le ℤ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) x13) → ∃ i, x13 = Nat.cast i from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :);
                                               have q21 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _
                                               (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q20 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q16 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q7.stage)
                                               (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11 (@Transfer.Prog.models_empty q10.stage) q12 :);
                                               have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q9) _ q13 :); (Transfer.tr_eq _ _ _ (hnatCast q9) _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q14 :) :);
                                               have q17 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun i => e = hnatCast i) (fun i i_1 => q2 (q7.run i) = Nat.cast i_1) (@Transfer.tr_std q7.stage Type ℕ) q16 :);
                                               have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q8 q18)) :); (Transfer.doneBase q7.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ h0 _ q6 q20 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q21 :)
                                             exact Transfer.doneClose _ _ q23); clear e twist_nonneg he h0; intro e h0); exact ⟨e.toNat,(Int.toNat_of_nonneg h0).symm⟩
  have h := z.ok_powMat p i
  refine z.slot_ver hs hx (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               let q3 := q2.toSettings
                               let q4 := q3.u
                               let q5 := x + fare q2 p (hnatCast i)
                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                               let q8 := Tropic.Step.two q7
                               have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                               have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q7) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                               let q11 := Scale.v q4
                               let q12 : (Hy ℝ) := hintCast (hnatCast i)
                               let q13 : (Hy ℝ) := hnatCast q3.n
                               have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q15 := Tropic.Op.inv q7 2
                               let q16 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => q12)) (Tropic.fork q7 3 (fun h =>
                                                                  HPrime.log p) (Tropic.fork q7 4 (fun h => q12 * HPrime.log p) fun h => Tropic.Op.inv q7 q13))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q12 * HPrime.log p / q13)
                                 (Tropic.fork q7 7 (fun h => q12 / q13) fun h => x)) (Tropic.fork q7 9 (fun h => 1 / 2) (Tropic.fork q7 10 (fun h => q15) fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)))) }
                               have q17 := Tropic.spot_intro q7 q16 0 (Tropic.Step.one q7) 19 rfl rfl
                               have q18 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
                               have q19 := Tropic.spot_intro q7 q16 3 (HPrime.log p) 19 rfl rfl
                               have q20 := Tropic.spot_intro q7 q16 4 (q12 * HPrime.log p) 19 rfl rfl
                               have q23 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 x _ (@Tropic.spot_intro q7 q16 8 x 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 6 _ 19 rfl rfl) q5 _
                                 (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) rfl))
                               have q40 := Tropic.Mag.ofUnit q7 q16 q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q18
                               have q46 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q13 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                               have q48 := fun (q45 : Tropic.Good q7 false false (Tropic.Op.inv q7 q13)) => have q47 := (Iff.mp (@Tropic.Step.inv_good q7 q13 _ rfl _ _) q45 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                               have q54 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
                               have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q16 9 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 10 q15 19 rfl rfl) _ _ q54
                               have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 11 _ 19 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q7 q16 9 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                               have q57 := Tropic.spot_intro q7 q16 11 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                               have q58 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                               have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                               have q63 := fun (q53 : ¬Tropic.Promo q7 true q15 (HPrime.log p)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q53)
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q56) _ q59 :);
                                 (Tropic.Lin.finish q7 q16 true q15 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q7 q16 10 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 19 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                    (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q60 0
                                    (@Tropic.checked q7 q16 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q61) :)
                               have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                               have q67 := fun (q65 : Tropic.Good q7 false false q15) => Tropic.Op.scalePos _ _ _ _ q61 (Tropic.Step.of_zero _ _ true q65)
                               have q68 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q17 (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q64 q67) (Tropic.Mag.rootMark q7 q11)
                               have q71 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                               have q73 := fun (q1 : ¬Scale.Mod q4 q5) => have q25 := (Tropic.Step.cmp_z q7 q11 q5 (Tropic.Step.one q7) q1 :); have q29 := (fun (q24 : Tropic.Cmp q7 q8 q5 x) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q16 8 x 19 rfl rfl) _ _ q17 hx (Tropic.Step.cmp_link _ _ _ _ q24 q25) (Tropic.Mag.rootMark q7 q11) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 x 19 rfl rfl) q24 q25 (Tropic.Mag.twoMark q7 q11) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                 (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) (@Tropic.checked q7 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
                                 have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 8 x 19 rfl rfl) q29 :); have q34 := (fun (q22 : ¬Tropic.Cmp q7 q8 q5 (q12 * HPrime.log p / q13)) =>
                                 have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q16 6 _ 19 rfl rfl) q22 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q30 (Tropic.Pack.spot
                                 (Nat.pow 19 6)) q31 :); (Tropic.Lin.finish q7 q16 false q5 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                 (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q32) 0 (@Tropic.checked q7 q16 _ 19 rfl rfl) q25 :) :); have q36 := (fun (q21 : Tropic.Good q7 false false (q12 * HPrime.log p)) =>
                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q25 (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q13) q21) :); have q37 := (Tropic.Mag.ofMul _ _ _ _
                                 (Tropic.spot_intro q7 q16 2 q12 19 rfl rfl) _ _ q19 _ _ q20 rfl q36 :); have q38 := (Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.ofMul q7 q16 _ _ q20 _ _ (@Tropic.spot_intro q7 q16 5 _ 19 rfl rfl) _ _
                                 (@Tropic.spot_intro q7 q16 6 _ 19 rfl rfl) (@Tropic.Op.divRow q7 _ q13) (@Tropic.Step.cmp_link q7 q8 q5 _ (Classical.byContradiction q34) q25)) :); have q39 := (Tropic.Mag.ofUnit _ _ q11 _ q37 :);
                                 have q41 := (Tropic.Mag.plus _ _ _ _ q39 _ q38 :); have q44 := (fun (q42 : Tropic.Good q7 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q25 (@Tropic.Step.prod_left q7 _ _ _
                                 (@Tropic.Op.divRow q7 _ q13) (@Tropic.Step.prod_left q7 q12 _ _ rfl q42)) :); have q49 := (Tropic.Step.prod_nz q7 q12 (Tropic.Op.inv q7 q13) (q12 / q13) (Tropic.Op.divRow q7 q12 q13) q44 q48 :);
                                 have q50 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q16 2 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 7 _ 19 rfl rfl)
                                 (Tropic.Op.divRow q7 q12 q13) q49 :); have q51 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q50) :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q7 q16 q11 q11 _ _
                                 (@Tropic.spot_intro q7 q16 7 _ 19 rfl rfl) _ _ q17 he q49 (Tropic.Mag.rootMark q7 q11)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q7 q16 q11 q8 q5 _
                                 (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 6 _ 19 rfl rfl) (Classical.byContradiction q34) q25 (Tropic.Mag.twoMark q7 q11)) :); have q70 := (Tropic.Mag.plus _ _ _ _
                                 (Tropic.Mag.plus _ _ _ _ q40 _ q41) _ (Tropic.Mag.plus _ _ _ _ q52 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q5 19 rfl rfl) q1 q10 _ q70 q71 :);
                                 (Tropic.Mag.finish _ _ q72 :)
                               exact Classical.byContradiction q73)) hm (hm.twist p (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 := z.toParams
                                                                                         let q3 := Params.d q2
                                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                         let q6 := Tropic.Step.two q5
                                                                                         let q7 := q2.toSettings
                                                                                         let q8 := Scale.v q7.G
                                                                                         let q9 := Tropic.Step.one q5
                                                                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                         have q11 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) q8 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                         let q12 := Scale.v q7.u
                                                                                         let q13 := Scale.v q3
                                                                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                         let q15 : (Hy ℝ) := hintCast (hnatCast i) / hnatCast q7.n
                                                                                         let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q13) (Tropic.fork q5 2 (fun h =>
                                                                                           Tropic.Step.cost q5 q13) fun h => q15) }
                                                                                         have q17 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 q13) 7 rfl rfl
                                                                                         let q18 := Tropic.Mag.join q5 q12 q13
                                                                                         have q19 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q13)
                                                                                           (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q18)
                                                                                         have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                                           (@Tropic.Mag.rootMark q5 _))) _ q19
                                                                                         have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl))) _ q20
                                                                                         have q22 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                         have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) q14 q11 _ q21 q22
                                                                                         have q24 := Tropic.Mag.leftMark q5 q18 q12 q13 (Tropic.Mag.rootMark q5 q18)
                                                                                         have q26 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                                                         have q29 := fun (q1 : ¬Scale.Mod q3 (load q2 (hnatCast i))) => have q25 := (Tropic.Mag.weak q5 q16 q18 q12 q15 (Tropic.Pack.spot (Nat.pow 7 3))
                                                                                           (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) he
                                                                                           (Tropic.Step.cmp_z q5 q13 q15 q9 q1) q24 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q1 q11 _ q25 q26 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q27) :)
                                                                                         exact Classical.byContradiction q29))) h (by 
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := z.toParams
                                                                     let q3 := q2.toSettings
                                                                     let q4 := Scale.v q3.u
                                                                     let q5 := x + Params.ht q2 (powMat q2 p (hnatCast i))
                                                                     let q6 := x + fare q2 p (hnatCast i)
                                                                     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                     let q9 := q5 - q6
                                                                     let q10 := max q9 0
                                                                     let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
                                                                     let q12 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => x) fun h => Params.ht q2 (powMat q2 p (hnatCast i)))
                                                                                                        (Tropic.fork q8 2 (fun h => q5) (Tropic.fork q8 3 (fun h => hintCast (hnatCast i) * HPrime.log p / hnatCast q3.n) fun h => q6)))
                                                                                                        (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q9) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 q10 q9) fun h => q10)) (Tropic.fork q8 8
                                                                       (fun h => q11) (Tropic.fork q8 9 (fun h => Tropic.Step.zero q8) fun h => Tropic.Op.sub q8 (Params.ht q2 (powMat q2 p (hnatCast i))) (hintCast
                                                                       (hnatCast i) * HPrime.log p / hnatCast q3.n)))) }
                                                                     have q13 := Tropic.spot_intro q8 q12 3 (hintCast (hnatCast i) * HPrime.log p / hnatCast q3.n) 23 rfl rfl
                                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 x 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) _ _
                                                                       (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl) (Tropic.Op.subRow q8 q5 q6)
                                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 x 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) _ _
                                                                       (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl) rfl
                                                                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q8 q12 9 _ 23 rfl rfl) q10 _ (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ (@Tropic.Lin.radd q8 q12 _ _
                                                                       (@Tropic.spot_intro q8 q12 10 _ 23 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                                                     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) q10 _
                                                                       (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q9)) _ q18
                                                                     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ q19
                                                                     have q21 := Tropic.spot_intro q8 q12 9 (Tropic.Step.zero q8) 23 rfl rfl
                                                                     have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
                                                                     have q23 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                                                     have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) (Tropic.Pack.spot (Nat.pow 23 9)) q23
                                                                     have q26 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ q21 q10 _
                                                                       (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 _)))
                                                                     have q27 := Tropic.Lin.ofGood _ _ false q10 false _ _ q21 rfl
                                                                     let q32 := Tropic.Step.one q8
                                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q8 (Tropic.Step.two q8) (Scale.v q3.G) q32) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                     have q35 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) q32 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                                     have q41 := Tropic.spot_intro q8 q12 10 (Tropic.Op.sub q8 (Params.ht q2 (powMat q2 p (hnatCast i))) (hintCast (hnatCast i) * HPrime.log p / hnatCast q3.n)) 23 rfl rfl
                                                                     have q42 := @Iff.mp (Params.ht q2 (powMat q2 p (hnatCast i)) ≤ fare q2 p (hnatCast i)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Params.ht q2 (powMat q2 p
                                                                       (hnatCast i))) (hintCast (hnatCast i) * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q8 _ _) (ht_powMat q2 p i)
                                                                     have q51 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q33 := (fun (q31 : ¬Tropic.Cmp q8 q4 q32 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                                                                       have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q35 :); have q38 := (fun (q25 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) =>
                                                                       have q28 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q25 :); have q29 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                                                                       (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q27 (Tropic.Pack.spot (Nat.pow 23 8)) q29 :);
                                                                       (Tropic.Lin.finish q8 q12 false q10 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0
                                                                       (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :);
                                                                       have q40 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 23 6))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q41 q42) :); have q49 := (fun
                                                                       (q44 : Tropic.Good q8 true true q11) => have q45 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9 (Tropic.Step.zero q8)) q44 :);
                                                                       have q46 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 23 9)) q27 (Tropic.Pack.spot (Nat.pow 23 8)) q46 :); (Tropic.Lin.finish q8 q12 false q10 false (Tropic.Pack.spot (Nat.pow 23 7))
                                                                       (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                                                                       (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q26 _ q47) 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :);
                                                                       (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                                                                          (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                                                          (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.spot (Nat.pow 23 9)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q43) 0
                                                                          (@Tropic.checked q8 q12 _ 23 rfl rfl) q49 :)
                                                                     exact Classical.byContradiction q51)) ?_
  intro q _
  rw [Swatch.twist_at]
  split
  · subst q
    exact z.flies_twist ..
  · exact h.flies ..

theorem turn_inverse (hs : z.Live s) (he : z.d.Mod (z.fare p e)) :
    let f := z.ver s (z.powMat p e)
    let g := z.ver s (z.powMat p (-e))
    f.comp g = Hom.id _ ∧ g.comp f = Hom.id _ := by
  dsimp only
  have a : z.Cheap (z.powMat p e) := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toParams
                                         let q3 := powMat q2 p e
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.two q5
                                         let q7 := q2.toSettings
                                         let q8 := Tropic.Step.one q5
                                         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                         have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                         let q12 := |fare q2 p e|
                                         let q13 := hintCast e * HPrime.log p / hnatCast q7.n
                                         let q14 := Tropic.Op.sub q5 q12 q13
                                         let q15 := price q2 q3
                                         let q16 := Tropic.Op.neg q5 q13
                                         let q17 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q15) (Tropic.fork q5 2 (fun h => q13) fun h => q14)) (Tropic.fork q5 5
                                           (Tropic.fork q5 4 (fun h => q16) fun h => Tropic.Step.zero q5) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q12 q16) fun h => Tropic.Op.sub q5 q15 q12))) }
                                         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q12 15 rfl rfl)
                                           (Tropic.Op.subRow q5 q12 q13)
                                         have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q17 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q12 15 rfl rfl)
                                           (Tropic.Op.subRow q5 q12 q16)
                                         have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                         have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 2 q13 15 rfl rfl) _ _
                                           (@Tropic.spot_intro q5 _ 5 _ 15 rfl rfl) (@Tropic.Op.negRow q5 q13))) _ q20
                                         have q22 := Tropic.spot_intro q5 q17 5 (Tropic.Step.zero q5) 15 rfl rfl
                                         have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                         have q24 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 (Tropic.Step.of_zero _ _ true q23)
                                         have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q24
                                         have q29 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q5 q17 _ q18 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 8 _ 15 rfl rfl) q12 _
                                           (Tropic.spot_intro q5 q17 6 q12 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) (@Tropic.Op.subRow q5 q15 q12)))
                                         have q37 := Tropic.spot_intro q5 q17 8 (Tropic.Op.sub q5 q15 q12) 15 rfl rfl
                                         have q38 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q15 q12)) (Tropic.Op.leSub q5 q15 q12) (price_powMat q2 p e)
                                         have q59 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                         have q61 := fun (q1 : ¬Cheap q2 q3) => have q33 := (fun (q30 : Tropic.Promo q5 true q15 q13) => have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q17 _ _ q13 _
                                           (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) q8 _ (Tropic.spot_intro q5 q17 0 q8 15 rfl rfl) he (@Tropic.Step.cmp_link q5 q6 q15 q13 (@Tropic.Step.promo_cmp q5 q15 q13 _ q30)
                                           (@Tropic.Step.cmp_z q5 _ q15 q8 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q17 _ q6 q15 _ (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl)
                                           (@Tropic.Step.promo_cmp q5 q15 q13 _ q30) (@Tropic.Step.cmp_z q5 _ q15 q8 q1) (@Tropic.Mag.twoMark q5 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q5 q17 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) q1 q10 _ q31 (@Tropic.checked q5 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :);
                                           have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 2))) q34 :); have q43 := (fun (q40 : Tropic.Good q5 true true q15) => have q41 := (Tropic.Step.sign_zero q5 q15 (price_nonneg q2 q3) q40 :); (Tropic.Step.cmp_z q5 (Scale.v
                                           (Params.d q2)) q15 q8 q1 q41 :) :); have q45 := (fun (q28 : ¬Tropic.Cmp q5 q6 q15 q14) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 3 q14 15 rfl rfl) q28 :);
                                           have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q38) :);
                                           (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q5 q17 _ 15 rfl rfl) q43 :) :);
                                           have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (@Tropic.Step.cmp_z q5 _ q15 q8 q1) :); have q47 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q12 q16) true
                                           (Tropic.Op.maxComp q5 q13 q16 q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q17 7 _ 15 rfl rfl) q47 :); have q53 := (fun (q50 : Tropic.Good q5 true true q14) =>
                                           have q51 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q5 q13 q16) q50 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (@Tropic.Step.cmp_z q5 _ q15 q8 q1) q51 :) :);
                                           have q55 := (fun (q11 : ¬Tropic.Promo q5 false q14 q13) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) q11 :); have q27 := (Tropic.Lin.times _ _ _ _
                                           (Tropic.Pack.spot (Nat.pow 15 2)) q26 2 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q48 :); (Tropic.Lin.finish q5 q17 true q14 true
                                           (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                           (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q49) 0 (@Tropic.checked q5 q17 _ 15 rfl rfl) q53 :) :);
                                           have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) _ _
                                           (Tropic.spot_intro q5 q17 0 q8 15 rfl rfl) he (Tropic.Step.cmp_link _ q6 _ _ q56 q46) (Tropic.Mag.rootMark q5 (Scale.v (Params.d q2))) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _
                                           (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q6 q15 _ (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q17 3 q14 15 rfl rfl) (Classical.byContradiction q45)
                                           (@Tropic.Step.cmp_z q5 _ q15 q8 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q17 _ q6 q14 _ (Tropic.spot_intro q5 q17 3 q14 15 rfl rfl) q13 _
                                           (Tropic.spot_intro q5 q17 2 q13 15 rfl rfl) q56 q46 (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q8 15 rfl rfl) _ _
                                           (Tropic.spot_intro q5 q17 1 q15 15 rfl rfl) q1 q10 _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
                                         exact Classical.byContradiction q61)
  have b : z.Cheap (z.powMat p (-e)) := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toParams
                                            let q3 := powMat q2 p (-e)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.two q5
                                            let q7 := q2.toSettings
                                            let q8 := Tropic.Step.one q5
                                            have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                            have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                            let q12 := |fare q2 p (-e)|
                                            let q13 : (Hy ℝ) := hnatCast q7.n
                                            let q14 := hintCast (-e) * HPrime.log p / q13
                                            let q15 := Tropic.Op.sub q5 q12 q14
                                            let q16 := hintCast e * HPrime.log p / q13
                                            let q17 := price q2 q3
                                            let q18 := Tropic.Op.neg q5 q14
                                            let q19 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q17) fun h => q16)) (Tropic.fork q5 3 (fun h =>
                                                                               q15) (Tropic.fork q5 4 (fun h => -fare q2 p e) fun h => Tropic.Step.zero q5))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q14 (-fare q2 p e))
                                              (Tropic.fork q5 7 (fun h => q14) fun h => q18)) (Tropic.fork q5 9 (fun h => q12) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q12 q18) fun h => Tropic.Op.sub q5 q17 q12))) }
                                            have q20 := Tropic.spot_intro q5 q19 6 (Tropic.Op.sub q5 q14 (-fare q2 p e)) 29 rfl rfl
                                            have q21 := Tropic.spot_intro q5 q19 4 (-fare q2 p e) 29 rfl rfl
                                            have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q5 q19 7 q14 29 rfl rfl) (Tropic.Op.subRow q5 q14 (-fare q2 p e))
                                            have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                                            have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 29 rfl rfl) q16 _ (@Tropic.spot_intro q5 _ 2 q16 29 rfl rfl) _ _
                                              (@Tropic.spot_intro q5 _ 5 _ 29 rfl rfl) (@Tropic.Op.negRow q5 q16)) 2) _ q23
                                            have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q15 _ (@Tropic.spot_intro q5 q19 3 q15 29 rfl rfl) q14 _ (Tropic.spot_intro q5 q19 7 q14 29 rfl rfl) q12 _
                                              (@Tropic.spot_intro q5 q19 9 q12 29 rfl rfl) (@Tropic.Op.subRow q5 q12 q14))) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 10 _ 29 rfl rfl) q18 _
                                              (@Tropic.spot_intro q5 q19 8 q18 29 rfl rfl) q12 _ (@Tropic.spot_intro q5 q19 9 q12 29 rfl rfl) (@Tropic.Op.subRow q5 q12 q18))
                                            have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 8 q18 29 rfl rfl) q14 _ (Tropic.spot_intro q5 q19 7 q14 29 rfl rfl) _ _
                                              (@Tropic.spot_intro q5 q19 5 _ 29 rfl rfl) (@Tropic.Op.negRow q5 q14))) _ q25
                                            have q27 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                            have q28 := Tropic.spot_intro q5 q19 5 (Tropic.Step.zero q5) 29 rfl rfl
                                            have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                            have q30 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 (Tropic.Step.of_zero _ _ false q29)
                                            have q31 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 29 5)) q30
                                            have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 _) (@fare_neg_exp z p e))
                                            have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q20 q34) 2
                                            have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q21 q16 _ (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) _ _ q28 (@Tropic.Op.negRow q5 q16))) _ q22
                                            have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 q15 _ (@Tropic.spot_intro q5 q19 3 q15 29 rfl rfl) q14 _
                                              (Tropic.spot_intro q5 q19 7 q14 29 rfl rfl) q12 _ (@Tropic.spot_intro q5 q19 9 q12 29 rfl rfl) (@Tropic.Op.subRow q5 q12 q14)) _ (@Tropic.Lin.radd q5 q19 _ _
                                              (@Tropic.spot_intro q5 q19 11 _ 29 rfl rfl) q12 _ (@Tropic.spot_intro q5 q19 9 q12 29 rfl rfl) q17 _ (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) (@Tropic.Op.subRow q5 q17 q12)))
                                            have q39 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q28 (Tropic.Step.of_zero _ _ true q29)
                                            have q47 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 _) (@fare_neg_exp z p e))
                                            have q49 := Tropic.spot_intro q5 q19 11 (Tropic.Op.sub q5 q17 q12) 29 rfl rfl
                                            have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q17 q12)) (Tropic.Op.leSub q5 q17 q12) (price_powMat q2 p (-e))
                                            have q73 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
                                            have q75 := fun (q1 : ¬Cheap q2 q3) => have q43 := (fun (q40 : Tropic.Promo q5 false q17 q16) => have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q19 _ _ q16 _
                                              (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q19 0 q8 29 rfl rfl) he (@Tropic.Step.cmp_link q5 q6 q17 q16 (@Tropic.Step.promo_cmp q5 q17 q16 _ q40)
                                              (@Tropic.Step.cmp_z q5 _ q17 q8 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q6 q17 _ (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) q16 _
                                              (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q17 q16 _ q40) (@Tropic.Step.cmp_z q5 _ q17 q8 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                              have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) q1 q10 _ q41 (@Tropic.checked q5 q19 _ 29 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q42 :) :); have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 29 5))) q39 (Tropic.Pack.spot (Nat.pow 29 2)) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q38) _ q45 :); have q56 := (fun
                                              (q53 : Tropic.Good q5 true true q17) => have q54 := (Tropic.Step.sign_zero q5 q17 (price_nonneg q2 q3) q53 :); (Tropic.Step.cmp_z q5 (Scale.v (Params.d q2)) q17 q8 q1 q54 :) :); have q58 := (fun
                                              (q36 : ¬Tropic.Cmp q5 q6 q17 q15) => have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 3 q15 29 rfl rfl) q36 :); have q51 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q49 q50) :);
                                              have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q20 q47) _ q51 :); (Tropic.Lin.finish q5 q19 true q17 true
                                              (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                              (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.spot
                                              (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 29 11)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0 (@Tropic.checked q5 q19 _ 29 rfl rfl) q56 :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q58) (@Tropic.Step.cmp_z q5 _ q17 q8 q1) :); have q60 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q12 q18) true (Tropic.Op.maxComp q5 q14 q18 q59) :);
                                              have q61 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q5 q19 10 _ 29 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 29 10))) q61 :); have q67 := (fun (q64 : Tropic.Good q5 true true q15) => have q65 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q5 q14 q18) q64 :); (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q58) (@Tropic.Step.cmp_z q5 _ q17 q8 q1) q65 :) :); have q69 := (fun (q11 : ¬Tropic.Promo q5 true q15 q16) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                              (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) q11 :); have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q32 2 :);
                                              have q63 := (Tropic.Lin.plus _ _ _ _ _ q31 _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q62) :); (Tropic.Lin.finish q5 q19 true q15 true (Tropic.Pack.spot (Nat.pow 29 3))
                                              (@Tropic.spot_intro q5 _ 3 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.spot (Nat.pow 29 5)))
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 2) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 29 10)))))) q63 0 (@Tropic.checked q5 q19 _ 29 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :);
                                              have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q8 29 rfl rfl) he (Tropic.Step.cmp_link _ q6 _ _ q70 q59)
                                              (Tropic.Mag.rootMark q5 (Scale.v (Params.d q2))) :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q6 q17 _
                                              (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) q15 _ (Tropic.spot_intro q5 q19 3 q15 29 rfl rfl) (Classical.byContradiction q58) (@Tropic.Step.cmp_z q5 _ q17 q8 q1) (@Tropic.Mag.twoMark q5 _)) _
                                              (@Tropic.Mag.weak q5 q19 _ q6 q15 _ (Tropic.spot_intro q5 q19 3 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q5 q19 2 q16 29 rfl rfl) q70 q59 (@Tropic.Mag.twoMark q5 _))) :);
                                              have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q17 29 rfl rfl) q1 q10 _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
                                            exact Classical.byContradiction q75)
  rw [← z.ver_mul hs a b,← z.ver_mul hs b a,← z.powMat_add,← z.powMat_add,
     add_neg_cancel,neg_add_cancel,z.powMat_zero,z.ver_one hs]
  exact ⟨rfl,rfl⟩

theorem twist_vol (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) :
    (z.slot s x M).vol =ₐ[z.u.v] (z.slot s (x + z.fare p e) (M.twist p e)).vol := by
  have ls : z.Live s := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2.toSettings
                            let q6 := slotCap q2
                            let q7 := Tropic.Step.one q4
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                            let q9 := Tropic.Step.two q4
                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                            have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G q5))) (Tropic.Step.cmp_z _ _ _ _ q10)
                            have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q14 := Tropic.Op.inv q4 2
                            have q15 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q7 2) (Tropic.Op.oneRow q4)
                            let q16 := Tropic.Op.sub q4 q6 q7
                            let q17 := (Slot.a s)⁻¹
                            let q18 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                            let q19 := Tropic.Op.sub q4 q17 q6
                            let q20 := HB.a (Slot.I s)
                            let q21 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => HPrime.log p) fun h => q14))
                                                               (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) (Tropic.fork q4 6 (fun h => q16) fun h => q17))) (Tropic.fork q4 11
                              (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q18) fun h => HB.b (Slot.I s)) (Tropic.fork q4 10 (fun h => q19) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q20)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h =>
                              q20) fun h => 2 * Slot.a s) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 (Slot.t s) q6) fun h => Slot.t s)))) }
                            have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q21 4 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) _ _ q15
                            have q23 := Tropic.spot_intro q4 q21 2 (HPrime.log p) 25 rfl rfl
                            have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q21 5 _ 25 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q4 q21 4 (1 / 2) 25 rfl rfl) (Tropic.Op.subRow q4 (1 / 2) (HPrime.log p))
                            have q25 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
                            have q26 := Tropic.spot_intro q4 q21 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) 25 rfl rfl
                            have q27 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q4 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                            have q29 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                            have q31 := fun (q12 : ¬Tropic.Promo q4 true q14 (HPrime.log p)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q12)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q26 q27) :);
                              (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q4 _ 3 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 25 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q29) :)
                            have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                            have q35 := fun (q33 : Tropic.Good q4 false false q14) => Tropic.Op.scalePos _ _ _ _ q29 (Tropic.Step.of_zero _ _ true q33)
                            have q36 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q5 p) hp) (Tropic.Step.cmp_link _ q9 _ _ q32 q35) (Tropic.Mag.rootMark q4
                              (Scale.v q5.u))
                            have q38 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (@Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ (@Tropic.Lin.rscale q4 q21 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) 2 1 q29))
                            let q41 := Tropic.Step.zero q4
                            have q45 := fun (q40 : Tropic.Good q4 false false q20) => have q42 := (Iff.mpr (Tropic.Step.inv_good q4 q20 q17 rfl false false) q40 :); have q43 := (Iff.mp (Tropic.Step.inv_good q4 q20 q17 rfl true true)
                              (Tropic.Step.of_zero q4 q17 true q42) :); (@Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) q43 :)
                            have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.left _ _ hs) q45 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q18 _ (@Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q21 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) q20 _
                              (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q20 _ 1 2 rfl (Tropic.Op.castRow q4 2))))
                            have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q7 _
                              (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) 2 1 q29))
                            have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 9 _ 25 rfl rfl)
                              (@Tropic.Op.subRow q4 _ _)) _ q49
                            have q51 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                            have q53 := Tropic.spot_intro q4 q21 16 (Slot.t s) 25 rfl rfl
                            have q56 := fun (q54 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q41 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                              (Slot.t s) true q54)
                            have q57 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q56 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q62 := fun (q59 : Tropic.Good q4 false false q16) => have q60 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q59) :);
                              (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q60 :)
                            have q65 := Tropic.spot_intro q4 q21 9 (HB.b (Slot.I s)) 25 rfl rfl
                            have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ q65 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                            have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q17 _
                              (@Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (@Tropic.Op.subRow q4 q17 q6)))
                            have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 11 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) _ _ q65
                              (@Tropic.Op.subRow q4 _ q20))) 2
                            have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) 1 2
                              (@Tropic.Op.scaleMul q4 _ q20 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) _ _ q65
                              (@Tropic.Op.subRow q4 _ _))
                            have q70 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
                            have q74 := fun (q72 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.of_zero q4 q17 _ q72))
                            have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q74 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q85 := fun (q83 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q20)) => Iff.mp (Tropic.Op.ltNot q4 q20 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q20)
                              (@Tropic.Step.sign_cover q4 _ q83))
                            have q86 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q21 11 _ 25 rfl rfl) (Classical.byContradiction q85)
                            have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q86 2
                            have q88 := Tropic.spot_intro q4 q21 14 (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) 25 rfl rfl
                            have q89 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            have q90 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s))) q89 (b_le s)
                            have q91 := Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q88 q90)
                            have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (Tropic.Op.subRow q4 q17 q6)
                            have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 15 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ q53
                              (@Tropic.Op.subRow q4 _ q6)))
                            have q103 := fun (q101 : ¬Tropic.Good q4 true false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.sign_cover q4 q17 q101))
                            have q104 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (Classical.byContradiction q103)
                            have q105 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q100) (Tropic.Pack.spot (Nat.pow 25 7)) q104
                            have q125 := fun (q123 : ¬Tropic.Good q4 true false q14) => Tropic.Op.scalePos _ _ _ _ q29 (Tropic.Step.sign_cover _ _ q123)
                            have q126 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) (Classical.byContradiction q125)
                            have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q126 2
                            have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (@Tropic.Lin.ofGood q4 q21 _ q16 _ _ _ q88 q90) _ q127
                            have q132 := fun (q130 : Tropic.Good q4 true true q16) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q130)
                            have q148 := fun (q1 : ¬Live q2 s) => have q138 := (fun (q39 : Tropic.Cmp q4 q9 q6 q16) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q4 q21 _ q9 q6 _
                              (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _
                              (@Tropic.Mag.weak q4 q21 _ q9 q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :);
                              have q118 := (fun (q52 : Tropic.Promo q4 false q16 q18) => have q63 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl)
                              (Tropic.Step.promo_cmp _ _ _ _ q52) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q79 := (fun (q71 : Tropic.Cmp q4 q9 q18 q17) => have q77 := (Tropic.Mag.plus _ _ _ _ q76 _
                              (@Tropic.Mag.plus q4 q21 _ _ q63 _ (@Tropic.Mag.weak q4 q21 _ q9 q18 _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) q71 (@Tropic.Step.cmp_link q4 q9 q16 q18
                              (Tropic.Step.promo_cmp _ _ _ _ q52) q62) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _
                              (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _ q77 (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q80 :); have q94 := (fun
                              (q64 : ¬Tropic.Promo q4 false q18 q19) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q64 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                              (Nat.pow 25 10)) q82 _ q91 :); (Tropic.Lin.finish q4 q21 true q18 false (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) 2) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q92) 0
                              (@Tropic.checked q4 q21 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q52) :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q96 := (Tropic.Step.cmp_link _ q9 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q52) q62 :); have q97 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q95 q96 (Tropic.Mag.twoMark q4
                              (Scale.v q5.u)) :); have q109 := (fun (q106 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) => have q107 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q17 q6) (@Tropic.Step.sign_cover q4 q19
                              (@Tropic.Step.promo_sign q4 q18 q19 _ (Classical.byContradiction q94)))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 _ q106)) :); have q108 := (And.intro (@Iff.mpr _ _
                              (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q18 (Tropic.Step.promo_sign _ _ _ _ q52))) q107 :); (q1 q108 :) :); have q110 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                              (@Tropic.spot_intro q4 q21 15 _ 25 rfl rfl) (Classical.byContradiction q109) :); have q112 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94) :); have q114 := (fun (q98 : ¬Tropic.Cmp q4 q9 q19
                              (Slot.t s)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q98) (Tropic.Pack.spot (Nat.pow 25 15)) q110 :);
                              (Tropic.Lin.finish q4 q21 true q19 false (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 25 16))) (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q111) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q112 :) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) _ _ q53 (Classical.byContradiction q114) (Tropic.Step.cmp_link _ q9 _ _ q95 q96) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                              have q116 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q97 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _
                              (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q58 _ q116) (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                              have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 25 8)) q119 :); have q134 := (fun
                              (q47 : ¬Tropic.Cmp q4 q9 q16 q20) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) q47 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 25 12))) q121 2 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) :); (Tropic.Lin.finish q4 q21 true q16 true (Tropic.Pack.spot
                              (Nat.pow 25 6)) (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1)
                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 25 0)) 1))))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 25 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2)))) q129 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q132 :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) (Classical.byContradiction q134) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q136 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.weak q4 q21 _ q9 q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) _ q135 :);
                              have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q46 _ q136)
                              (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q138 :); have q144 := (fun
                              (q37 : ¬Tropic.Cmp q4 q9 q6 q14) => have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q37 :); have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 25 3))) q140 2 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q139 _ q141 :); (Tropic.Lin.finish q4 q21 false q6 true (Tropic.Pack.spot
                              (Nat.pow 25 1)) (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1))))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q142) 0
                              (@Tropic.checked q4 q21 _ 25 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _
                              (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) (Classical.byContradiction q144) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q146 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.weak q4 q21 _ q9 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) _ _ q23 q32 q35 (@Tropic.Mag.twoMark q4 _)) _ q145 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q36 _ q146) (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
                            exact Classical.byContradiction q148)
  have de : z.d.Mod (z.load e) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := Params.d q2
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := q2.toSettings
                                      let q7 := Tropic.Step.one q5
                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                      have q9 := Tropic.Step.cmp_link q5 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q8)
                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide q2) (Scale.v q3) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) 1 (Scale.v q3) 7 rfl rfl
                                      have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) 2 (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                                      have q13 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v q6.u) (Scale.v q3))
                                      have q14 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q12 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q10) q13
                                      have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q14
                                      have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 7 rfl rfl))) _ q15
                                      have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) 0 q7 7 rfl rfl
                                      have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.u) (Scale.v q3) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                      have q19 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 1))))))) 7 rfl rfl
                                      have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q11 q18 q9 _ q16 q19
                                      have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) 3 (hintCast e / hnatCast q6.n) 7 rfl rfl
                                      have q23 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v q6.u) (Scale.v q3))
                                      have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h =>
                                        hintCast e / hnatCast q6.n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                      have q28 := fun (q1 : ¬Scale.Mod q3 (load q2 e)) => have q22 := (Tropic.Step.cmp_z q5 (Scale.v q3) (hintCast e / hnatCast q6.n) q7 q1 :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q17 he q22
                                        (Tropic.Mag.leftMark _ _ _ _ q23) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q21 q1 q9 _ q24 q25 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) :)
                                      exact Classical.byContradiction q28)
  have h := z.slot_vol ls (show z.u.Mod (x + z.fare p e) by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toParams
                                                             let q3 := q2.toSettings
                                                             let q4 := q3.u
                                                             let q5 := x + fare q2 p e
                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                             let q8 := Tropic.Step.two q7
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                             have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q7) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             let q11 := Scale.v q4
                                                             let q12 : (Hy ℝ) := hnatCast q3.n
                                                             have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q14 := Tropic.Op.inv q7 2
                                                             let q15 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h =>
                                                                                                hintCast e)) (Tropic.fork q7 3 (fun h => HPrime.log p) (Tropic.fork q7 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q7 q12)))
                                                                                                (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => hintCast e * HPrime.log p / q12) (Tropic.fork q7 7 (fun h => hintCast e / q12) fun h => x))
                                                               (Tropic.fork q7 9 (fun h => 1 / 2) (Tropic.fork q7 10 (fun h => q14) fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)))) }
                                                             have q16 := Tropic.spot_intro q7 q15 0 (Tropic.Step.one q7) 19 rfl rfl
                                                             have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                                                             have q18 := Tropic.spot_intro q7 q15 2 (hintCast e) 19 rfl rfl
                                                             have q19 := Tropic.spot_intro q7 q15 3 (HPrime.log p) 19 rfl rfl
                                                             have q20 := Tropic.spot_intro q7 q15 4 (hintCast e * HPrime.log p) 19 rfl rfl
                                                             have q23 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 x _ (@Tropic.spot_intro q7 q15 8 x 19 rfl rfl) _ _
                                                               (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) rfl))
                                                             have q40 := Tropic.Mag.ofUnit q7 q15 q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q17
                                                             have q46 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q12 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                             have q48 := fun (q45 : Tropic.Good q7 false false (Tropic.Op.inv q7 q12)) => have q47 := (Iff.mp (@Tropic.Step.inv_good q7 q12 _ rfl _ _) q45 :);
                                                               (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                                             have q54 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
                                                             have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q15 9 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 10 q14 19 rfl rfl) _ _ q54
                                                             have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 11 _ 19 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q7 q15 9 (1 / 2) 19 rfl rfl)
                                                               (@Tropic.Op.subRow q7 _ _))
                                                             have q57 := Tropic.spot_intro q7 q15 11 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                                             have q58 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                             have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                             have q63 := fun (q53 : ¬Tropic.Promo q7 true q14 (HPrime.log p)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q57 q58) :);
                                                               have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q56) _ q59 :);
                                                               (Tropic.Lin.finish q7 q15 true q14 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q7 q15 10 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q60 0 (@Tropic.checked q7 q15 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q61) :)
                                                             have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                                             have q67 := fun (q65 : Tropic.Good q7 false false q14) => Tropic.Op.scalePos _ _ _ _ q61 (Tropic.Step.of_zero _ _ true q65)
                                                             have q68 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q16 (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q64 q67) (Tropic.Mag.rootMark q7 q11)
                                                             have q71 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                               (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                                                             have q73 := fun (q1 : ¬Scale.Mod q4 q5) => have q25 := (Tropic.Step.cmp_z q7 q11 q5 (Tropic.Step.one q7) q1 :); have q29 := (fun (q24 : Tropic.Cmp q7 q8 q5 x) =>
                                                               have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) _ _ q16 hx (Tropic.Step.cmp_link _ _ _ _ q24 q25) (Tropic.Mag.rootMark q7 q11) :);
                                                               have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) q24 q25 (Tropic.Mag.twoMark q7 q11) :);
                                                               have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27)
                                                               (@Tropic.checked q7 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                               (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) q29 :); have q34 := (fun (q22 : ¬Tropic.Cmp q7 q8 q5 (hintCast e * HPrime.log p / q12)) =>
                                                               have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) q22 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                               (Nat.pow 19 8)) q30 (Tropic.Pack.spot (Nat.pow 19 6)) q31 :); (Tropic.Lin.finish q7 q15 false q5 false (Tropic.Pack.spot (Nat.pow 19 1))
                                                               (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                                               (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q23 _ q32) 0 (@Tropic.checked q7 q15 _ 19 rfl rfl) q25 :) :); have q36 := (fun (q21 : Tropic.Good q7 false false (hintCast e * HPrime.log p)) =>
                                                               Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q25 (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q12) q21) :);
                                                               have q37 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ q19 _ _ q20 rfl q36 :); have q38 := (Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.ofMul q7 q15 _ _ q20 _ _
                                                               (@Tropic.spot_intro q7 q15 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) (@Tropic.Op.divRow q7 _ q12) (@Tropic.Step.cmp_link q7 q8 q5 _
                                                               (Classical.byContradiction q34) q25)) :); have q39 := (Tropic.Mag.ofUnit _ _ q11 _ q37 :); have q41 := (Tropic.Mag.plus _ _ _ _ q39 _ q38 :); have q44 := (fun
                                                               (q42 : Tropic.Good q7 false false (hintCast e)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q25 (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q12)
                                                               (@Tropic.Step.prod_left q7 _ _ _ rfl q42)) :); have q49 := (Tropic.Step.prod_nz q7 (hintCast e) (Tropic.Op.inv q7 q12) (hintCast e / q12) (Tropic.Op.divRow q7
                                                               (hintCast e) q12) q44 q48 :); have q50 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ (@Tropic.spot_intro q7 q15 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 7 _ 19 rfl rfl)
                                                               (Tropic.Op.divRow q7 (hintCast e) q12) q49 :); have q51 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q50) :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _
                                                               (@Tropic.Mag.weak q7 q15 q11 q11 _ _ (@Tropic.spot_intro q7 q15 7 _ 19 rfl rfl) _ _ q16 he q49 (Tropic.Mag.rootMark q7 q11)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _
                                                               (@Tropic.Mag.weak q7 q15 q11 q8 q5 _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) (Classical.byContradiction q34) q25
                                                               (Tropic.Mag.twoMark q7 q11)) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) _ (Tropic.Mag.plus _ _ _ _ q52 _ q69) :);
                                                               have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) q1 q10 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                             exact Classical.byContradiction q73)) (hm.twist p de)
  rw [add_mul,z.index_twist ls hm hp de] at h
  have mf : z.G.Mod (z.fare p e * s.nu) := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := q3.G
                                               let q5 := fare q2 p e * Slot.nu s
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               let q8 := Scale.v q3.u
                                               let q9 := q3.bar
                                               let q10 := Tropic.Step.one q7
                                               have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               let q12 := Scale.v q3.r
                                               have q13 := Tropic.Step.cmp_link q7 q12 q9 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                               let q14 := Scale.v q4
                                               let q15 := Scale.v (Params.d q2)
                                               let q16 := Scale.v q3.h
                                               let q17 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q14 q8) q15) q12) q16
                                               let q18 : (Hy ℝ) := hnatCast q3.n
                                               let q19 := HB.ell (Slot.I s)
                                               let q20 := Slot.t s * Slot.ell s
                                               let q21 := Tropic.Op.sub q7 (Slot.nu s) (Slot.mu s / Slot.a s)
                                               let q22 := HB.a (Slot.I s)
                                               let q23 : (Tropic.Basis q7) := { base := 39, env := Tropic.fork q7 13 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q5) fun h => hintCast e))
                                                                                  (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => HPrime.log p) fun h => hintCast e * HPrime.log p) (Tropic.fork q7 5 (fun h => Tropic.Op.inv q7 q18) fun h =>
                                                                                  hintCast e * HPrime.log p / q18))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => Slot.nu s) (Tropic.fork q7 8 (fun h => (Slot.a s)⁻¹) fun h => Slot.t s))
                                                                                  (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => hintCast e / q18) fun h => q19) (Tropic.fork q7 12 (fun h => q20) fun h => Slot.mu s / Slot.a s))))
                                                                                  (Tropic.fork q7 20 (Tropic.fork q7 16 (Tropic.fork q7 14 (fun h => q21) (Tropic.fork q7 15 (fun h => q15) fun h => Tropic.Step.cost q7 q15))
                                                 (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => q9) fun h => q16) (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 q16) fun h => q14))) (Tropic.fork q7 23 (Tropic.fork q7 21 (fun h =>
                                                 Tropic.Step.cost q7 q14) (Tropic.fork q7 22 (fun h => Tropic.Op.sub q7 q10 q19) fun h => Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s))) (Tropic.fork q7 25 (Tropic.fork q7 24 (fun h =>
                                                 Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q7 (HB.b (Slot.I s)) q22) (Tropic.fork q7 26 (fun h => q22) fun h => HB.b (Slot.I s))))) }
                                               have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl)
                                               have q25 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q24)
                                               have q26 := Tropic.spot_intro q7 q23 2 (hintCast e) 39 rfl rfl
                                               have q27 := Tropic.spot_intro q7 q23 3 (HPrime.log p) 39 rfl rfl
                                               have q28 := Tropic.spot_intro q7 q23 4 (hintCast e * HPrime.log p) 39 rfl rfl
                                               have q33 := Tropic.Op.divRow q7 (hintCast e * HPrime.log p) q18
                                               have q40 := Tropic.spot_intro q7 q23 8 ((Slot.a s)⁻¹) 39 rfl rfl
                                               let q42 := Tropic.Step.zero q7
                                               have q44 := fun (q41 : Tropic.Good q7 false false (Slot.a s)⁻¹) => @Iff.mp (0 < q22) (¬Tropic.Good q7 true true q22) (Tropic.Op.ltNot q7 q42 q22) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                 (@Tropic.Step.inv_good q7 q22 _ rfl _ _) (@Tropic.Step.of_zero q7 _ _ q41))
                                               have q45 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q17 _ q12 (@Tropic.Mag.leftMark q7 q17 _ q16 (@Tropic.Mag.rootMark q7 q17)))
                                               have q46 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q44 (Tropic.Mag.rightMark _ _ _ _ q45)
                                               have q50 := fun (q48 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q42 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.of_zero q7 (Slot.t s) true q48)
                                               have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 9 (Slot.t s) 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q50
                                                 (Tropic.Mag.rightMark _ _ _ _ q45)
                                               have q56 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q18 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                               have q58 := fun (q55 : Tropic.Good q7 false false (Tropic.Op.inv q7 q18)) => have q57 := (Iff.mp (@Tropic.Step.inv_good q7 q18 _ rfl _ _) q55 :); (Tropic.Step.cmp_z _ _ _ _ q56 q57 :)
                                               have q65 := fun (q63 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q42 q19) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.of_zero q7 q19 true q63)
                                               have q66 := Tropic.Step.prod_nz q7 (Slot.t s) q19 q20 rfl q50 q65
                                               have q67 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 9 (Slot.t s) 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q19 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q20 39 rfl rfl) rfl q66
                                               have q68 := Tropic.spot_intro q7 q23 13 (Slot.mu s / Slot.a s) 39 rfl rfl
                                               have q69 := Tropic.Step.prod_nz _ q20 _ (Slot.mu s / Slot.a s) (Tropic.Op.divRow q7 q20 q22) q66 q44
                                               have q70 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 12 q20 39 rfl rfl) _ _ q40 _ _ q68 (Tropic.Op.divRow q7 q20 q22) q69
                                               have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q67) _ (Tropic.Mag.ofUnit _ _ q17 _ q70)
                                               have q77 := Tropic.spot_intro q7 q23 7 (Slot.nu s) 39 rfl rfl
                                               let q79 := Tropic.Step.two q7
                                               have q80 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q21 _ (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl) _ _ q68 _ _ q77
                                                 (@Tropic.Op.subRow q7 _ _)))
                                               have q89 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 22 _ 39 rfl rfl) q19 _
                                                 (Tropic.spot_intro q7 q23 11 q19 39 rfl rfl) q10 _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (@Tropic.Op.subRow q7 q10 q19)))
                                               have q93 := fun (q91 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q19)
                                                 (@Tropic.Step.sign_cover q7 _ q91))
                                               have q94 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q23 22 _ 39 rfl rfl) (Classical.byContradiction q93)
                                               have q97 := fun (q88 : ¬Tropic.Cmp q7 q79 q19 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) q88 :);
                                                 have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q90 (Tropic.Pack.spot (Nat.pow 39 22)) q94 :);
                                                 (Tropic.Lin.finish q7 q23 true q19 true (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.spot_intro q7 q23 11 q19 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 0))) (Tropic.Pack.spot (Nat.pow 39 22)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q7 q23 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q42 q19) (HB.ell_pos
                                                 (Slot.I s))) :)
                                               have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 11 q19 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (Classical.byContradiction q97) q65
                                                 (Tropic.Mag.twoMark q7 q17)
                                               have q102 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q17 _ q12 (@Tropic.Mag.leftMark q7 q17 _ q16 (@Tropic.Mag.rootMark q7 q17)))
                                               have q103 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 16 _ 39 rfl rfl) q102
                                               have q104 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide q2) q15 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               have q105 := Tropic.Mag.weak _ _ _ q79 _ _ (Tropic.spot_intro q7 q23 15 q15 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 16 _ 39 rfl rfl) (Tropic.Step.cost_lb q7 q15)
                                                 (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q7 q17)
                                               have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q24) _ (Tropic.Mag.plus _ _ _ _ q103 _ q105)
                                               have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 15 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                 (@gaps_d q2))) q13 _ q106 (@Tropic.checked q7 q23 _ 39 rfl rfl)
                                               have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 17 q9 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                 (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q7 q17 _ q12 (@Tropic.Mag.leftMark q7 q17 _ q16 (@Tropic.Mag.rootMark q7 q17)))
                                               have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 17 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@gaps_d q2))) q13 _ q108 (@Tropic.checked q7 q23 _ 39 rfl rfl)
                                               have q111 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q112 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q16 q10) (@Iff.refl _) (And.left (And.right q111))
                                               have q113 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 19 _ 39 rfl rfl) (@Tropic.Mag.rightMark q7 q17 _ q16 (@Tropic.Mag.rootMark q7 q17))
                                               have q114 := Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q7 q23 q17 q79 q16 _ (Tropic.spot_intro q7 q23 18 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 19 _ 39 rfl rfl)
                                                 (@Tropic.Step.cost_lb q7 q16) (@Tropic.Step.cmp_z q7 q12 q16 q10 q112) (Tropic.Mag.twoMark q7 q17))
                                               have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q24) _ q114
                                               have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q16 39 rfl rfl) q112 q13 _ q115 (@Tropic.checked q7 q23 _ 39 rfl rfl)
                                               have q117 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 21 _ 39 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q45)
                                               have q118 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q14 q10) (@Iff.refl _) (@And.right _ _ (And.right q111))
                                               have q119 := Tropic.Mag.weak _ _ _ q79 _ _ (Tropic.spot_intro q7 q23 20 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 21 _ 39 rfl rfl) (Tropic.Step.cost_lb q7 q14)
                                                 (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q7 q17)
                                               have q120 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q24) _ (Tropic.Mag.plus _ _ _ _ q117 _ q119)
                                               have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 20 q14 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (And.right q111))) q13 _ q120 (@Tropic.checked q7 q23 _ 39 rfl rfl)
                                               have q131 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 23 _ 39 rfl rfl) _ _ q77 _ _
                                                 (@Tropic.spot_intro q7 q23 24 _ 39 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.radd q7 q23 q21 _ (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl) _ _ q68 _ _ q77
                                                 (@Tropic.Op.subRow q7 _ _)))
                                               have q132 := Tropic.spot_intro q7 q23 24 (Slot.mu s / Slot.b s) 39 rfl rfl
                                               have q136 := fun (q134 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q42 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.sign_cover _ _ q134)
                                               have q139 := fun (q137 : ¬Tropic.Good q7 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q42 q19) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.sign_cover _ _ q137)
                                               have q140 := Tropic.Step.prod_sign q7 (Slot.t s) q19 q20 rfl false false (Classical.byContradiction q136) (Classical.byContradiction q139)
                                               let q142 := Tropic.Op.inv q7 (HB.b (Slot.I s))
                                               have q143 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 25 _ 39 rfl rfl) q22 _
                                                 (Tropic.spot_intro q7 q23 26 q22 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 27 _ 39 rfl rfl) (@Tropic.Op.subRow q7 _ q22)))
                                               have q144 := Tropic.spot_intro q7 q23 27 (HB.b (Slot.I s)) 39 rfl rfl
                                               have q145 := Tropic.Step.inv_good q7 (HB.b (Slot.I s)) q142 rfl true true
                                               have q149 := fun (q147 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) q22)) => Iff.mp (Tropic.Op.ltNot q7 q22 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                 (@Tropic.Op.leSub q7 _ q22) (@Tropic.Step.sign_cover q7 _ q147))
                                               have q150 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q7 q23 25 _ 39 rfl rfl) (Classical.byContradiction q149)
                                               have q153 := fun (q141 : ¬Tropic.Good q7 true false q142) => have q146 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q144 (Iff.mp q145 (Tropic.Step.sign_cover _ _ q141)) :);
                                                 have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))) q146 (Tropic.Pack.spot (Nat.pow 39 25)) q150 :);
                                                 (Tropic.Lin.finish q7 q23 true q22 true (Tropic.Pack.spot (Nat.pow 39 26)) (Tropic.spot_intro q7 q23 26 q22 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 39 27))) (Tropic.Pack.spot (Nat.pow 39 25)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q151) 0 (@Tropic.checked q7 q23 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q42 q22) (HB.a_pos
                                                 (Slot.I s))) :)
                                               have q154 := Tropic.Step.prod_sign q7 q20 q142 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q7 q20 (HB.b (Slot.I s))) false false q140 (Classical.byContradiction q153)
                                               have q155 := fun (q133 : Tropic.Promo q7 false q21 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q133 q154
                                               have q156 := Tropic.Lin.plus _ _ _ _ _ q131 (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q132 q155)
                                               have q157 := Tropic.spot_intro q7 q23 23 (Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s)) 39 rfl rfl
                                               have q158 := Tropic.Op.leSub q7 (Slot.mu s / Slot.b s) (Slot.nu s)
                                               have q159 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s))) q158 (And.left (Slot.nu_bounds s))
                                               have q171 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
                                                 (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))))))) 39 rfl rfl
                                               have q175 := fun (q1 : ¬Scale.Mod q4 q5) => have q31 := (fun (q29 : Tropic.Good q7 false false (hintCast e * HPrime.log p)) => Tropic.Step.cmp_z q7 q14 q5 q10 q1
                                                 (@Tropic.Step.prod_left q7 _ _ q5 rfl (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q18) q29)) :); have q32 := (Tropic.Mag.ofMul _ _ _ _ q26 _ _ q27 _ _ q28 rfl q31 :);
                                                 have q36 := (fun (q34 : Tropic.Good q7 false false (hintCast e * HPrime.log p / q18)) => Tropic.Step.cmp_z q7 q14 q5 q10 q1 (@Tropic.Step.prod_left q7 _ _ q5 rfl q34) :);
                                                 have q37 := (Tropic.Mag.ofMul _ _ _ _ q28 _ _ (@Tropic.spot_intro q7 q23 5 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 6 _ 39 rfl rfl) q33 q36 :); have q38 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.ofUnit _ _ q17 _ q32) _ (Tropic.Mag.ofUnit _ _ q17 _ q37) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 4) _ q38 :); have q47 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q7 q23 q17 _ (@Tropic.Mag.ofMul q7 q23 _ _ (@Tropic.spot_intro q7 q23 6 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 7 _ 39 rfl rfl) q5 _
                                                 (@Tropic.spot_intro q7 q23 1 q5 39 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q14 q5 q10 q1))) _ q46 :); have q54 := (fun (q52 : Tropic.Good q7 false false (hintCast e)) =>
                                                 Tropic.Step.cmp_z q7 q14 q5 q10 q1 (@Tropic.Step.prod_left q7 _ _ q5 rfl (@Tropic.Step.prod_left q7 _ _ _ q33 (@Tropic.Step.prod_left q7 _ _ _ rfl q52))) :);
                                                 have q59 := (Tropic.Step.prod_nz q7 (hintCast e) (Tropic.Op.inv q7 q18) (hintCast e / q18) (Tropic.Op.divRow q7 (hintCast e) q18) q54 q58 :); have q60 := (Tropic.Mag.ofMul _ _ _ _ q26 _ _
                                                 (@Tropic.spot_intro q7 q23 5 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 10 _ 39 rfl rfl) (Tropic.Op.divRow q7 (hintCast e) q18) q59 :); have q61 := (Tropic.Mag.ofUnit _ _ q17 _
                                                 (Tropic.Mag.negUnit _ _ _ q60) :); have q62 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q51 _ q61) :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q23 q17 q8 _ _
                                                 (@Tropic.spot_intro q7 q23 10 _ 39 rfl rfl) q10 _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) he q59 (Tropic.Mag.rightMark _ _ _ _ q45)) _ q71 :); have q75 := (fun
                                                 (q73 : Tropic.Good q7 false false (HPrime.log p)) => Tropic.Step.cmp_z q7 q14 q5 q10 q1 (@Tropic.Step.prod_left q7 _ _ q5 rfl (@Tropic.Step.prod_left q7 _ _ _ q33
                                                 (@Tropic.Step.prod_right q7 _ _ _ rfl q73))) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) (@Tropic.Op.impApp _ _
                                                 (@Settings.on_p q3 p) hp) q75 (Tropic.Mag.rightMark _ _ _ _ q45) :); have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 q17 _ (@Tropic.Mag.ofMul q7 q23 _ _
                                                 (@Tropic.spot_intro q7 q23 6 _ 39 rfl rfl) _ _ q77 q5 _ (Tropic.spot_intro q7 q23 1 q5 39 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q14 q5 q10 q1))) _ (@Tropic.Mag.plus q7 q23 q17 _ q46 _ q51) :);
                                                 have q83 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q7 q23 q17 _ (@Tropic.Mag.weak q7 q23 q17 q8 _ _ (@Tropic.spot_intro q7 q23 10 _ 39 rfl rfl) q10 _
                                                 (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) he q59 (Tropic.Mag.rightMark _ _ _ _ q45)) _ (Tropic.Mag.ofUnit _ _ q17 _ q67)) :); have q86 := (fun (q84 : Tropic.Good q7 false false
                                                 (Slot.nu s)) => Tropic.Step.cmp_z q7 q14 q5 q10 q1 (@Tropic.Step.prod_right q7 _ _ q5 rfl q84) :); have q123 := (fun (q81 : Tropic.Cmp q7 q79 (Slot.nu s) (Slot.mu s / Slot.a s)) =>
                                                 have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q68 q81 q86 (Tropic.Mag.twoMark q7 q17) :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q17 _
                                                 (Tropic.Mag.ofUnit _ _ q17 _ q70) _ q76) _ (Tropic.Mag.plus _ _ _ _ q87 _ q98) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q82) _
                                                 (Tropic.Mag.plus _ _ _ _ q83 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q5 39 rfl rfl) q1 q13 _ q100
                                                 (@Tropic.checked q7 q23 _ 39 rfl rfl) :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q107) q109 :); have q122 := (Tropic.Mag.joinOut _ _ _ _
                                                 (Tropic.Mag.joinOut _ _ _ _ q110 q116) q121 :); (Tropic.Mag.finish _ _ q122 :) :); have q124 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q68 q123 :); have q128 := (fun
                                                 (q78 : ¬Tropic.Cmp q7 q79 (Slot.nu s) q21) => have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl) q78 :); have q126 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 39 13)) q124 (Tropic.Pack.spot (Nat.pow 39 14)) q125 :); (Tropic.Lin.finish q7 q23 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 39 7)) q77 (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q126) 0 (@Tropic.checked q7 q23 _ 39 rfl rfl) q86 :) :);
                                                 have q129 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl) (Classical.byContradiction q128) q86 (Tropic.Mag.twoMark q7 q17) :); have q164 := (fun
                                                 (q161 : Tropic.Good q7 true false q21) => have q162 := (Tropic.Step.sign_zero _ _ q161 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ _) (@And.right _ _ (Slot.nu_bounds s))) :);
                                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q86 q162 :) :); have q166 := (fun (q130 : ¬Tropic.Cmp q7 q79 q21 (Slot.mu s / Slot.a s)) =>
                                                 have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q157 q159) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))
                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q68 q130) :); (Tropic.Lin.finish q7 q23 true q21 false (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 7))))) (Tropic.Pack.spot (Nat.pow 39 24))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) 0 (@Tropic.checked q7 q23 _ 39 rfl rfl) q164 :) :); have q167 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q86 :);
                                                 have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 14 q21 39 rfl rfl) _ _ q68 (Classical.byContradiction q166) q167 (Tropic.Mag.twoMark q7 q17) :);
                                                 have q169 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q129) _ (Tropic.Mag.plus _ _ _ _ q98 _ q168) :); have q170 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.plus _ _ _ _ q39 _ q62) _ (Tropic.Mag.plus _ _ _ _ q72 _ q169) :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q10 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q23 1 q5 39 rfl rfl) q1 q13 _ q170 q171 :); have q173 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q107) q109 :);
                                                 have q174 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q116) q121 :); (Tropic.Mag.finish _ _ q174 :)
                                               exact Classical.byContradiction q175)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.u
   let q5 := q3.G
   let q6 := Roof.fast (Settings.roof q3)
   let q7 := Scale.R.val (vol (slot z s x M) q6)
   let q8 := fare q2 p e
   let q9 := Scale.R.val (vol (slot z s (x + q8) (Swatch.twist M p e)) q6)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.two q12
   let q14 := q7 - q9
   let q15 := q8 * Slot.nu s
   let q16 := Scale.res q5 q15
   let q17 := Tropic.Step.one q12
   have q18 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 15 (Scale.R.val (index z s M) - Scale.R.val q16) 35 rfl rfl
   have q19 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 16 (Scale.R.val q16) 35 rfl rfl
   have q20 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 17 (Scale.R.val (index z s M)) 35 rfl rfl
   have q21 := Tropic.Op.subRow q12 (Scale.R.val (index z s M)) (Scale.R.val q16)
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21)
   have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q12 _ 14 _ 35 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q12 _ 18 _ 35 rfl rfl) rfl
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 12 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 14 _ 35 rfl rfl) rfl) _
     (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 _ _ (@Tropic.Lin.radd q12 _ q14 _ (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) q9 _ (@Tropic.spot_intro q12 _ 8 q9 35 rfl rfl) q7 _ (@Tropic.spot_intro q12 _ 9 q7 35 rfl rfl)
     (@Tropic.Op.subRow q12 q7 q9)) _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 10 _ 35 rfl rfl) q15 _ (@Tropic.spot_intro q12 _ 11 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 12 _ 35 rfl rfl) rfl)) _ q24
   have q26 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 19 (q9 - (Scale.R.val
     (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16))) 35 rfl rfl
   have q27 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 18 (Scale.R.val
     (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)) 35 rfl rfl
   have q28 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 8 q9 35 rfl rfl
   have q29 := Tropic.Op.subRow q12 q9 (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16))
   have q30 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 13 (Scale.R.val (intercept z s)) 35 rfl rfl
   have q31 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 10 (x * Slot.nu s) 35 rfl rfl
   have q32 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 20 (Scale.R.val (intercept z s) + x * Slot.nu s) 35 rfl rfl
   have q33 := @Eq.refl (Hy ℝ) (Scale.R.val (intercept z s) + x * Slot.nu s)
   have q34 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 22 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 21 _ 35 rfl rfl) q7 _ (@Tropic.spot_intro q12 _ 9 q7 35 rfl rfl)
     (@Tropic.Op.subRow q12 q7 _))) _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 0 _ 35 rfl rfl) _ _ q19 q15 _ (@Tropic.spot_intro q12 _ 11 q15 35 rfl rfl) (@Tropic.Op.subRow q12 q15 _))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ _ _ q32 _ _ q20 _ _ (@Tropic.spot_intro q12 _ 21 _ 35 rfl rfl) rfl)) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.h) (Scale.v q5) q17) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q43 := Tropic.Step.cmp_link q12 (Scale.v q3.sharp) (Scale.v q5) q17 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q42)
   have q49 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 22 (q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val
     (index z s M))) 35 rfl rfl
   have q50 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 1 q17 35 rfl rfl
   have q51 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q17 (q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))) (@Iff.refl _) (slot_vol _ ls hx hm)
   have q53 := Tropic.checked q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                       (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                       (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) 35 rfl rfl
   have q56 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 0 (q15 - Scale.R.val q16) 35 rfl rfl
   have q61 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q5) q4) (Scale.v q3.r)) (Scale.v q3.h))
   have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
   have q66 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q3.bar q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 3 _ 35 rfl rfl) q66 q43 _ (@Tropic.Mag.weak q12 _ _ _ _ _ (@Tropic.spot_intro q12 _ 3 _ 35 rfl rfl) q17 _ q50 (@And.right _ _ (@Settings.on_r q3))
     (@Tropic.Step.cmp_z q12 q4 _ q17 q66) (@Tropic.Mag.rightMark q12 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61))) (@Tropic.checked q12 _ _ 35 rfl rfl)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.r) (Scale.v q3.h) q17) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   have q69 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 4 (Scale.v q3.h) 35 rfl rfl
   have q70 := Tropic.spot_intro q12 ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3
                                          (fun h => q3.bar) fun h => Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12
                                          (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9) (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15)
     (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s))) (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val
     (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h => Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h =>
     Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) 5 (Tropic.Step.cost q12 (Scale.v q3.h)) 35 rfl rfl
   have q71 := Tropic.Mag.twoMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Scale.v q5) q4) (Scale.v q3.r)) (Scale.v q3.h))
   have q72 := Tropic.Mag.weak _ _ _ q13 _ _ q69 _ _ q70 (Tropic.Step.cost_lb q12 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q68) q71
   have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 _ _ _ _ (@Tropic.spot_intro q12 _ 5 _ 35 rfl rfl) (@Tropic.Mag.rightMark q12 _ _ _ q61)) _ q72
   have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ q50)) _ q73
   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 4 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q43 _ q74 (@Tropic.checked q12 _ _ 35 rfl rfl)
   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ q50)) _ (@Tropic.Mag.plus q12 _ _ _ (@Tropic.Mag.marked q12 _ _ _ _ (@Tropic.spot_intro q12 _ 7 _ 35 rfl rfl)
     (@Tropic.Mag.leftMark q12 _ _ q4 q62)) _ (@Tropic.Mag.weak q12 _ _ q13 _ _ (@Tropic.spot_intro q12 _ 6 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 7 _ 35 rfl rfl) (@Tropic.Step.cost_lb q12 _) (Tropic.Step.cmp_z _ _ _ _ q42) q71))
   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 6 _ 35 rfl rfl) q42 q43 _ q77 (@Tropic.checked q12 _ _ 35 rfl rfl)
   have q80 := fun (q1 : ¬AlmostEq q4 q7 q9) => have q41 := (fun (q40 : ¬Tropic.Cmp q12 q4 q17 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q43 :);
     have q46 := (fun (q39 : Tropic.Cmp q12 q13 q14 (q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)))) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
     (@Tropic.spot_intro q12 _ 1 q17 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ _ _ _ q39 q44) _ (@Tropic.Mag.plus q12 _ q4 _ (@Tropic.Mag.weak q12 _ q4 q4 q17 _ (@Tropic.spot_intro q12 _ 1 q17 35 rfl rfl) q14 _
     (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) (Classical.byContradiction q41) q43 (@Tropic.Mag.rootMark q12 q4)) _ (@Tropic.Mag.weak q12 _ q4 q13 q14 _ (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) _ _ q26 q39 q44
     (@Tropic.Mag.twoMark q12 q4))) (@Tropic.checked q12 _ _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.plus q12
     ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3 (fun h => q3.bar) fun h =>
          Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12 (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9)
          (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15) (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s)))
     (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h =>
     Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val
     (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) false q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
     (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot
     (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Lin.ofZero _ _ false q14 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q26 q46) :); have q55 := (fun (q48 : Tropic.Cmp q12 q13 q14 (q7 - (Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))) => have q52 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q12 _ q4 q4 q17 _ q50 q14 _ (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) (Classical.byContradiction q41) q43 (@Tropic.Mag.rootMark q12 q4)) _ (@Tropic.Mag.weak q12 _ q4 q13 q14 _
     (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) _ _ q49 q48 q44 (@Tropic.Mag.twoMark q12 q4)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q51 (Tropic.Step.cmp_link _ _ _ _ q48 q44) _ q52 q53 :);
     (Tropic.Mag.finish _ _ q54 :) :); have q59 := (fun (q10 : ¬Tropic.Cmp q12 q13 q14 (q15 - Scale.R.val q16)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q49 q55)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q56 q10) :); (Tropic.Lin.finish q12
     ({ base := 35, env := Tropic.fork q12 10 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15 - Scale.R.val q16) fun h => q17) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3 (fun h => q3.bar) fun h =>
          Scale.v q3.h))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 (Scale.v q3.h)) (Tropic.fork q12 6 (fun h => Scale.v q5) fun h => Tropic.Step.cost q12 (Scale.v q5))) (Tropic.fork q12 8 (fun h => q9)
          (Tropic.fork q12 9 (fun h => q7) fun h => x * Slot.nu s)))) (Tropic.fork q12 16 (Tropic.fork q12 13 (Tropic.fork q12 11 (fun h => q15) (Tropic.fork q12 12 (fun h => x * Slot.nu s + q15) fun h => Scale.R.val (intercept z s)))
     (Tropic.fork q12 14 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15)) (Tropic.fork q12 15 (fun h => Scale.R.val (index z s M) - Scale.R.val q16) fun h => Scale.R.val q16))) (Tropic.fork q12 19 (Tropic.fork q12 17 (fun h =>
     Scale.R.val (index z s M)) (Tropic.fork q12 18 (fun h => Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val (index z s M - q16)) fun h => q9 - (Scale.R.val (intercept z s) + (x * Slot.nu s + q15) + Scale.R.val
     (index z s M - q16)))) (Tropic.fork q12 20 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s) (Tropic.fork q12 21 (fun h => Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)) fun h => q7 - (Scale.R.val
     (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))))) }) false q14 false (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot
     (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q57) 0 (@Tropic.checked q12 _ _ 35 rfl rfl) q44 :) :);
     have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q44 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) (Classical.byContradiction q41) q43
     (Tropic.Mag.rightMark _ _ _ _ q62) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.weak q12 _ _ q13 q14 _ (@Tropic.spot_intro q12 _ 2 q14 35 rfl rfl) _ _ q56 (Classical.byContradiction q59) q44
     (@Tropic.Mag.twoMark q12 _)) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q5 _) mf)) q60 _ q64 (@Tropic.checked q12 _ _ 35 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q67) q75 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q78) :)
   exact Classical.byContradiction q80)

private theorem twist_exact (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) :
    (z.slot s x M).Budget z.u (z.slot s (x + z.fare p e) (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  rcases le_total 0 e with h|h
  · exact z.twist_nonneg hs hp hx hm he h
  have hy : z.u.Mod (x + z.fare p e) := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toParams
                                            let q3 := q2.toSettings
                                            let q4 := q3.u
                                            let q5 := x + fare q2 p e
                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                            let q8 := Tropic.Step.two q7
                                            have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                            have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q7) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                            let q11 := Scale.v q4
                                            let q12 : (Hy ℝ) := hnatCast q3.n
                                            have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q14 := Tropic.Op.inv q7 2
                                            let q15 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) (Tropic.fork q7 1 (fun h => q5) fun h => hintCast e))
                                                                               (Tropic.fork q7 3 (fun h => HPrime.log p) (Tropic.fork q7 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q7 q12))) (Tropic.fork q7 8
                                              (Tropic.fork q7 6 (fun h => hintCast e * HPrime.log p / q12) (Tropic.fork q7 7 (fun h => hintCast e / q12) fun h => x)) (Tropic.fork q7 9 (fun h => 1 / 2) (Tropic.fork q7 10 (fun h => q14)
                                              fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)))) }
                                            have q16 := Tropic.spot_intro q7 q15 0 (Tropic.Step.one q7) 19 rfl rfl
                                            have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                                            have q18 := Tropic.spot_intro q7 q15 2 (hintCast e) 19 rfl rfl
                                            have q19 := Tropic.spot_intro q7 q15 3 (HPrime.log p) 19 rfl rfl
                                            have q20 := Tropic.spot_intro q7 q15 4 (hintCast e * HPrime.log p) 19 rfl rfl
                                            have q23 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 x _ (@Tropic.spot_intro q7 q15 8 x 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) q5 _
                                              (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) rfl))
                                            have q40 := Tropic.Mag.ofUnit q7 q15 q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q17
                                            have q46 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q12 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                            have q48 := fun (q45 : Tropic.Good q7 false false (Tropic.Op.inv q7 q12)) => have q47 := (Iff.mp (@Tropic.Step.inv_good q7 q12 _ rfl _ _) q45 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                            have q54 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 (Tropic.Step.one q7) 2) (Tropic.Op.oneRow q7)
                                            have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q15 9 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 10 q14 19 rfl rfl) _ _ q54
                                            have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 11 _ 19 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q7 q15 9 (1 / 2) 19 rfl rfl)
                                              (@Tropic.Op.subRow q7 _ _))
                                            have q57 := Tropic.spot_intro q7 q15 11 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                            have q58 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                            have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                            have q63 := fun (q53 : ¬Tropic.Promo q7 true q14 (HPrime.log p)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q14 _ q56) _ q59 :); (Tropic.Lin.finish q7 q15 true q14 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q7 q15 10 q14 19 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 19 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q60 0 (@Tropic.checked q7 q15 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q61) :)
                                            have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                            have q67 := fun (q65 : Tropic.Good q7 false false q14) => Tropic.Op.scalePos _ _ _ _ q61 (Tropic.Step.of_zero _ _ true q65)
                                            have q68 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q16 (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q64 q67) (Tropic.Mag.rootMark q7 q11)
                                            have q71 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 1)))))))) 19 rfl rfl
                                            have q73 := fun (q1 : ¬Scale.Mod q4 q5) => have q25 := (Tropic.Step.cmp_z q7 q11 q5 (Tropic.Step.one q7) q1 :); have q29 := (fun (q24 : Tropic.Cmp q7 q8 q5 x) =>
                                              have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) _ _ q16 hx (Tropic.Step.cmp_link _ _ _ _ q24 q25) (Tropic.Mag.rootMark q7 q11) :);
                                              have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) q24 q25 (Tropic.Mag.twoMark q7 q11) :);
                                              have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) (@Tropic.checked q7 q15 _ 19 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 8 x 19 rfl rfl) q29 :); have q34 := (fun (q22 : ¬Tropic.Cmp q7 q8 q5
                                              (hintCast e * HPrime.log p / q12)) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl) q22 :); have q32 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.spot (Nat.pow 19 8)) q30 (Tropic.Pack.spot (Nat.pow 19 6)) q31 :); (Tropic.Lin.finish q7 q15 false q5 false (Tropic.Pack.spot (Nat.pow 19 1))
                                              (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q32) 0
                                              (@Tropic.checked q7 q15 _ 19 rfl rfl) q25 :) :); have q36 := (fun (q21 : Tropic.Good q7 false false (hintCast e * HPrime.log p)) => Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q34) q25 (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q12) q21) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ q19 _ _ q20 rfl q36 :);
                                              have q38 := (Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.ofMul q7 q15 _ _ q20 _ _ (@Tropic.spot_intro q7 q15 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl)
                                              (@Tropic.Op.divRow q7 _ q12) (@Tropic.Step.cmp_link q7 q8 q5 _ (Classical.byContradiction q34) q25)) :); have q39 := (Tropic.Mag.ofUnit _ _ q11 _ q37 :);
                                              have q41 := (Tropic.Mag.plus _ _ _ _ q39 _ q38 :); have q44 := (fun (q42 : Tropic.Good q7 false false (hintCast e)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q25
                                              (@Tropic.Step.prod_left q7 _ _ _ (@Tropic.Op.divRow q7 _ q12) (@Tropic.Step.prod_left q7 _ _ _ rfl q42)) :); have q49 := (Tropic.Step.prod_nz q7 (hintCast e) (Tropic.Op.inv q7 q12)
                                              (hintCast e / q12) (Tropic.Op.divRow q7 (hintCast e) q12) q44 q48 :); have q50 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ (@Tropic.spot_intro q7 q15 5 _ 19 rfl rfl) _ _
                                              (@Tropic.spot_intro q7 q15 7 _ 19 rfl rfl) (Tropic.Op.divRow q7 (hintCast e) q12) q49 :); have q51 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q50) :);
                                              have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q7 q15 q11 q11 _ _ (@Tropic.spot_intro q7 q15 7 _ 19 rfl rfl) _ _ q16 he q49 (Tropic.Mag.rootMark q7 q11)) :);
                                              have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q7 q15 q11 q8 q5 _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 6 _ 19 rfl rfl)
                                              (Classical.byContradiction q34) q25 (Tropic.Mag.twoMark q7 q11)) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) _ (Tropic.Mag.plus _ _ _ _ q52 _ q69) :);
                                              have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 1 q5 19 rfl rfl) q1 q10 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                            exact Classical.byContradiction q73)
  have k := z.twist_nonneg (e := -e) hs hp hy
    (hm.twist p (e := e) (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              let q3 := Params.d q2
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.two q5
                              let q7 := q2.toSettings
                              let q8 := Scale.v q7.G
                              let q9 := Tropic.Step.one q5
                              have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q11 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) q8 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q10)
                              let q12 := Scale.v q7.u
                              let q13 := Scale.v q3
                              have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                              let q15 : (Hy ℝ) := hintCast e / hnatCast q7.n
                              let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q13) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q13) fun h => q15) }
                              have q17 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 q13) 7 rfl rfl
                              let q18 := Tropic.Mag.join q5 q12 q13
                              have q19 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q18)
                              have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q19
                              have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl))) _ q20
                              have q22 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                              have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) q14 q11 _ q21 q22
                              have q24 := Tropic.Mag.leftMark q5 q18 q12 q13 (Tropic.Mag.rootMark q5 q18)
                              have q26 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                              have q29 := fun (q1 : ¬Scale.Mod q3 (load q2 e)) => have q25 := (Tropic.Mag.weak q5 q16 q18 q12 q15 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q9 (Tropic.Pack.spot
                                (Nat.pow 7 0)) (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) he (Tropic.Step.cmp_z q5 q13 q15 q9 q1) q24 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) _ _
                                (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q1 q11 _ q25 q26 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q27) :)
                              exact Classical.byContradiction q29))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := z.toParams
                                                                          let q3 := q2.toSettings
                                                                          let q4 := q3.u
                                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                          let q7 := Tropic.Step.one q6
                                                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) (Scale.v q3.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                          have q9 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                          let q11 : (Hy ℝ) := hintCast (-e)
                                                                          let q12 : (Hy ℝ) := hnatCast q3.n
                                                                          have q13 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 6
                                                                            (-hintCast e) 13 rfl rfl
                                                                          have q14 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 4
                                                                            (hintCast e) 13 rfl rfl
                                                                          have q15 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 7
                                                                            (Tropic.Step.zero q6) 13 rfl rfl
                                                                          have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.negRow q6 (hintCast e))
                                                                          have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 13 rfl rfl) _ _ q13 q11 _ (@Tropic.spot_intro q6 _ 2 q11 13 rfl rfl)
                                                                            (@Tropic.Op.subRow q6 q11 _))
                                                                          have q18 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                          have q19 := Tropic.Lin.ofGood _ _ false q11 false _ _ q15 rfl
                                                                          have q20 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 13 7)) q19
                                                                          have q21 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 8
                                                                            (Tropic.Op.sub q6 q11 (-hintCast e)) 13 rfl rfl
                                                                          have q22 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q11 (-hintCast e))) (Tropic.Op.eqSub q6 q11 (-hintCast e)) (@hintCast_neg ℝ Real.instRing e)
                                                                          let q25 := Scale.v q4
                                                                          have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.sharp) q12 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                          have q34 := fun (q31 : Tropic.Good q6 false false (Tropic.Op.inv q6 q12)) => have q33 := (Iff.mp (@Tropic.Step.inv_good q6 q12 _ rfl _ _) q31 :);
                                                                            (Tropic.Step.cmp_z _ _ _ _ q32 q33 :)
                                                                          have q36 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 3
                                                                            (Tropic.Op.inv q6 q12) 13 rfl rfl
                                                                          have q37 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 5
                                                                            (hintCast e / q12) 13 rfl rfl
                                                                          have q42 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11
                                                                            (-hintCast e)))) }) 0 q7 13 rfl rfl
                                                                          have q43 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2
                                                                                                                (fun h => q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h =>
                                                                            hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) 1
                                                                            (q11 / q12) 13 rfl rfl
                                                                          have q44 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2 (fun h =>
                                                                                                             q11) fun h => Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h => hintCast e / q12)
                                                                            (Tropic.fork q6 6 (fun h => -hintCast e) (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                                          have q46 := fun (q1 : ¬Scale.Mod q4 (load q2 (-e))) => have q27 := (fun (q24 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_z q6 q25 (q11 / q12) q7 q1
                                                                            (@Tropic.Step.prod_left q6 q11 _ _ (@Tropic.Op.divRow q6 q11 q12) q24) :); have q29 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q11 (hintCast e)) =>
                                                                            have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q10) (Tropic.Pack.spot
                                                                            (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q22) :); (Tropic.Lin.finish q6
                                                                            ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11 / q12) (Tropic.fork q6 2 (fun h => q11) fun h =>
                                                                                 Tropic.Op.inv q6 q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hintCast e) fun h => hintCast e / q12) (Tropic.fork q6 6 (fun h => -hintCast e)
                                                                            (Tropic.fork q6 7 (fun h => Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 q11 (-hintCast e)))) }) false q11 false (Tropic.Pack.spot (Nat.pow 13 2))
                                                                            (@Tropic.spot_intro q6 _ 2 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.spot (Nat.pow 13 7)))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
                                                                            (@Tropic.checked q6 _ _ 13 rfl rfl) q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q27 :); have q35 := (Tropic.Step.prod_nz _
                                                                            (hintCast e) _ (hintCast e / q12) (@Tropic.Op.divRow q6 _ _) q30 q34 :); have q38 := (Tropic.Mag.ofMul _ _ _ _ q14 _ _ q36 _ _ q37 (Tropic.Op.divRow q6
                                                                            (hintCast e) q12) q35 :); have q39 := (Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q38) :); have q40 := (Tropic.Mag.ofUnit _ _ q25 _
                                                                            (@Tropic.Mag.ofMul q6 _ q11 _ (@Tropic.spot_intro q6 _ 2 q11 13 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q6 _ 1 _ 13 rfl rfl) (@Tropic.Op.divRow q6 q11 q12)
                                                                            (@Tropic.Step.cmp_z q6 q25 _ q7 q1)) :); have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q39) _ (@Tropic.Mag.plus q6 _ q25 _
                                                                            (@Tropic.Mag.weak q6 _ q25 q25 _ _ q37 q7 _ (@Tropic.spot_intro q6 _ 0 q7 13 rfl rfl) he q35 (@Tropic.Mag.rootMark q6 q25)) _ (@Tropic.Mag.weak q6 _ q25 _ q11 _
                                                                            (@Tropic.spot_intro q6 _ 2 q11 13 rfl rfl) _ _ q14 (Classical.byContradiction q29) q27 (@Tropic.Mag.twoMark q6 q25))) :);
                                                                            have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ q43 q1 q9 _ q41 q44 :); (Tropic.Mag.finish _ _ q45 :)
                                                                          exact Classical.byContradiction q46)) (neg_nonneg.mpr h)
  rw [z.fare_neg_exp,add_neg_cancel_right,← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k
  have inv := z.turn_inverse (s := s) (e := e) (p := p) (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toParams
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := q2.toSettings
                                                             let q6 := slotCap q2
                                                             let q7 := Tropic.Step.one q4
                                                             have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.d q2)) q5.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                             have q10 := Tropic.Step.cmp_link q4 (Scale.v (Settings.roof q5).r) q5.bar q7 (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                             have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q13 := Tropic.Op.inv q4 2
                                                             have q14 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q7 2) (Tropic.Op.oneRow q4)
                                                             let q15 := Tropic.Op.sub q4 q6 q7
                                                             let q16 := (Slot.a s)⁻¹
                                                             let q17 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                                             let q18 := Tropic.Op.sub q4 q16 q6
                                                             let q19 := HB.a (Slot.I s)
                                                             let q20 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h =>
                                                                                                HPrime.log p) fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log p))
                                                                                                (Tropic.fork q4 6 (fun h => q15) fun h => q16))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q17) fun h => HB.b (Slot.I s))
                                                               (Tropic.fork q4 10 (fun h => q18) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q19)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q19) fun h => 2 * Slot.a s)
                                                               (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 (Slot.t s) q6) fun h => Slot.t s)))) }
                                                             have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q20 4 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) _ _ q14
                                                             have q22 := Tropic.spot_intro q4 q20 2 (HPrime.log p) 25 rfl rfl
                                                             have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q20 5 _ 25 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q4 q20 4 (1 / 2) 25 rfl rfl) (Tropic.Op.subRow q4 (1 / 2)
                                                               (HPrime.log p))
                                                             have q24 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                                             have q25 := Tropic.spot_intro q4 q20 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log p)) 25 rfl rfl
                                                             have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q4 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                             have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                                             have q30 := fun (q11 : ¬Tropic.Promo q4 true q13 (HPrime.log p)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q25 q26) :);
                                                               (Tropic.Lin.finish q4 q20 true q13 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q4 _ 3 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl)
                                                                  (Tropic.Op.scalePos _ _ _ _ q28) :)
                                                             have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                                             have q34 := fun (q32 : Tropic.Good q4 false false q13) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.of_zero _ _ true q32)
                                                             let q35 := Tropic.Step.two q4
                                                             have q36 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q5 p) hp) (Tropic.Step.cmp_link _ q35 _ _ q31 q34)
                                                               (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                                             have q38 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.radd q4 q20 q15 _ (@Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q7 _
                                                               (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ (@Tropic.Lin.rscale q4 q20 q13 _
                                                               (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) 2 1 q28))
                                                             let q41 := Tropic.Step.zero q4
                                                             have q45 := fun (q40 : Tropic.Good q4 false false q19) => have q42 := (Iff.mpr (Tropic.Step.inv_good q4 q19 q16 rfl false false) q40 :); have q43 := (Iff.mp
                                                               (Tropic.Step.inv_good q4 q19 q16 rfl true true) (Tropic.Step.of_zero q4 q16 true q42) :);
                                                               (@Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I s)) q43 :)
                                                             have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.left _ _ hs) q45 (Tropic.Mag.rootMark q4
                                                               (Scale.v q5.u))
                                                             have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q17 _ (@Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q6 _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (@Tropic.Lin.rzNeg q4 q20 _
                                                               (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q19 _ 1 2 rfl
                                                               (Tropic.Op.castRow q4 2))))
                                                             have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q7 _
                                                               (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzNeg q4 q20 _
                                                               (@Tropic.Lin.rscale q4 q20 q13 _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) 2 1 q28))
                                                             have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) _ _
                                                               (@Tropic.spot_intro q4 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q49
                                                             have q51 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                                                             have q53 := Tropic.spot_intro q4 q20 16 (Slot.t s) 25 rfl rfl
                                                             have q56 := fun (q54 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q41 (Slot.t s)) (Slot.t_pos s)
                                                               (Tropic.Step.of_zero q4 (Slot.t s) true q54)
                                                             have q57 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q56 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                                             have q62 := fun (q59 : Tropic.Good q4 false false q15) => have q60 := (@Iff.mpr _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q59) :);
                                                               (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q60 :)
                                                             have q65 := Tropic.spot_intro q4 q20 9 (HB.b (Slot.I s)) 25 rfl rfl
                                                             have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ q65 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                                             have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q18 _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q6 _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q16 _ (@Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) (@Tropic.Op.subRow q4 q16 q6)))
                                                             have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 11 _ 25 rfl rfl) q19 _
                                                               (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) _ _ q65 (@Tropic.Op.subRow q4 _ q19))) 2
                                                             have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) q19 _
                                                               (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q19 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q20 _ _
                                                               (@Tropic.spot_intro q4 q20 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) _ _ q65 (@Tropic.Op.subRow q4 _ _))
                                                             have q70 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
                                                             have q74 := fun (q72 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (Tropic.Step.inv_good q4 q19 q16 rfl true true) (@Tropic.Step.of_zero q4 q16 _ q72))
                                                             have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q74
                                                               (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                                             have q85 := fun (q83 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q19)) => Iff.mp (Tropic.Op.ltNot q4 q19 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub q4 _ q19) (@Tropic.Step.sign_cover q4 _ q83))
                                                             have q86 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q20 11 _ 25 rfl rfl) (Classical.byContradiction q85)
                                                             have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q86 2
                                                             have q88 := Tropic.spot_intro q4 q20 14 (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) 25 rfl rfl
                                                             have q89 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                             have q90 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s))) q89 (b_le s)
                                                             have q91 := Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q88 q90)
                                                             have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl)
                                                               (Tropic.Op.subRow q4 q16 q6)
                                                             have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 15 _ 25 rfl rfl) q6 _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ q53 (@Tropic.Op.subRow q4 _ q6)))
                                                             have q103 := fun (q101 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                               (Tropic.Step.inv_good q4 q19 q16 rfl true true) (@Tropic.Step.sign_cover q4 q16 q101))
                                                             have q104 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) (Classical.byContradiction q103)
                                                             have q105 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q100) (Tropic.Pack.spot (Nat.pow 25 7)) q104
                                                             have q125 := fun (q123 : ¬Tropic.Good q4 true false q13) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.sign_cover _ _ q123)
                                                             have q126 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) (Classical.byContradiction q125)
                                                             have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q126 2
                                                             have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (@Tropic.Lin.ofGood q4 q20 _ q15 _ _ _ q88 q90) _ q127
                                                             have q132 := fun (q130 : Tropic.Good q4 true true q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q130)
                                                             have q148 := fun (q1 : ¬Live q2 s) => have q138 := (fun (q39 : Tropic.Cmp q4 q35 q6 q15) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q4 q20 _ q35 q6 _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) :);
                                                               have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.weak q4 q20 _ q35 q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39
                                                               (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :); have q118 := (fun (q52 : Tropic.Promo q4 false q15 q17) =>
                                                               have q63 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q62
                                                               (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q79 := (fun (q71 : Tropic.Cmp q4 q35 q17 q16) => have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q4 q20 _ _ q63 _
                                                               (@Tropic.Mag.weak q4 q20 _ q35 q17 _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) q71 (@Tropic.Step.cmp_link q4 q35 q15 q17
                                                               (Tropic.Step.promo_cmp _ _ _ _ q52) q62) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _ q77 (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :);
                                                               have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ true q17 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q80 :); have q94 := (fun (q64 : ¬Tropic.Promo q4 false q17 q18) =>
                                                               have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q64 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                               (Nat.pow 25 10)) q82 _ q91 :); (Tropic.Lin.finish q4 q20 true q17 false (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
                                                               (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 25 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 14)))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q92) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q52) :) :);
                                                               have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q96 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q62 :);
                                                               have q97 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q95 q96 (Tropic.Mag.twoMark q4
                                                               (Scale.v q5.u)) :); have q109 := (fun (q106 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) => have q107 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q6)
                                                               (@Tropic.Step.sign_cover q4 q18 (@Tropic.Step.promo_sign q4 q17 q18 _ (Classical.byContradiction q94)))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                                                               (@Tropic.Step.sign_cover q4 _ q106)) :); have q108 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q17
                                                               (Tropic.Step.promo_sign _ _ _ _ q52))) q107 :); (q1 q108 :) :); have q110 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q20 15 _ 25 rfl rfl)
                                                               (Classical.byContradiction q109) :); have q112 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94) :); have q114 := (fun (q98 : ¬Tropic.Cmp q4 q35 q18
                                                               (Slot.t s)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q98) (Tropic.Pack.spot
                                                               (Nat.pow 25 15)) q110 :); (Tropic.Lin.finish q4 q20 true q18 false (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 16)))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.spot (Nat.pow 25 15))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q105 _ q111) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl) q112 :) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) _ _ q53 (Classical.byContradiction q114) (Tropic.Step.cmp_link _ q35 _ _ q95 q96) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                                               have q116 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q97 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _ (Tropic.Mag.plus _ _ _ _ q58 _ q116) (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                                                               have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot
                                                               (Nat.pow 25 8)) q119 :); have q134 := (fun (q47 : ¬Tropic.Cmp q4 q35 q15 q19) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) q47 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q121 2 :);
                                                               have q129 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) :); (Tropic.Lin.finish q4 q20 true q15 true (Tropic.Pack.spot (Nat.pow 25 6))
                                                               (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1)))))))
                                                               (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2)))) q129 0 (@Tropic.checked q4 q20 _ 25 rfl rfl) q132 :) :);
                                                               have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) (Classical.byContradiction q134) q62
                                                               (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q20 _ q35 q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _
                                                               (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _ (Tropic.Mag.plus _ _ _ _ q46 _ q136) (@Tropic.checked q4 q20 _ 25 rfl rfl) :);
                                                               (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q138 :); have q144 := (fun
                                                               (q37 : ¬Tropic.Cmp q4 q35 q6 q13) => have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q37 :);
                                                               have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q140 2 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 6))) q139 _ q141 :); (Tropic.Lin.finish q4 q20 false q6 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))
                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q142) 0
                                                               (@Tropic.checked q4 q20 _ 25 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) (Classical.byContradiction q144) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                                               have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q20 _ q35 q13 _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) _ _ q22 q31 q34 (@Tropic.Mag.twoMark q4 _)) _ q145 :);
                                                               have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q8 q10 _ (Tropic.Mag.plus _ _ _ _ q36 _ q146)
                                                               (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
                                                             exact Classical.byContradiction q148)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         let q2 := z.toParams
                                                                                                         let q3 := Params.d q2
                                                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                         let q6 := q2.toSettings
                                                                                                         let q7 := Tropic.Step.one q5
                                                                                                         have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Settings.roof q6).h) (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                                                                         have q9 := Tropic.Step.cmp_link q5 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _)))
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                         let q10 := Scale.v q3
                                                                                                         let q11 := Tropic.Mag.join q5 q10 (Scale.v q6.u)
                                                                                                         let q12 : (Hy ℝ) := hnatCast q6.n
                                                                                                         let q13 := hintCast e * HPrime.log p / q12
                                                                                                         have q14 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 0 q7 17 rfl rfl
                                                                                                         have q15 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q14)
                                                                                                         have q19 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 2 (hintCast e) 17 rfl rfl
                                                                                                         have q20 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 3 (HPrime.log p) 17 rfl rfl
                                                                                                         have q21 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 4 (hintCast e * HPrime.log p) 17 rfl rfl
                                                                                                         have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (hintCast e * HPrime.log p)
                                                                                                         have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.sharp) q12 (hnatCast q6.T ^ 4) :) (@Iff.refl _) (@And.right _ _
                                                                                                           (@Settings.bounds q6))
                                                                                                         have q32 := fun (q29 : Tropic.Good q5 false false (Tropic.Op.inv q5 q12)) => have q31 := (Iff.mp
                                                                                                           (@Tropic.Step.inv_good q5 q12 _ rfl _ _) q29 :); (Tropic.Step.cmp_z _ _ _ _ q30 q31 :)
                                                                                                         have q42 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 1 q13 17 rfl rfl
                                                                                                         have q43 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                            (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                                                                                           (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12) (Tropic.fork q5 7
                                                                                                           (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 17 3)))))))) 17 rfl rfl
                                                                                                         have q45 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.u) q10 q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                                         have q46 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 7 q10 17 rfl rfl
                                                                                                         have q47 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q13)
                                                                                                                                               (Tropic.fork q5 2 (fun h => hintCast e) fun h => HPrime.log p)) (Tropic.fork q5 5
                                                                                                           (Tropic.fork q5 4 (fun h => hintCast e * HPrime.log p) fun h => Tropic.Op.inv q5 q12) (Tropic.fork q5 6 (fun h => hintCast e / q12)
                                                                                                           (Tropic.fork q5 7 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }) 8 (Tropic.Step.cost q5 q10) 17 rfl rfl
                                                                                                         have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q46 _ _ q47 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q45)
                                                                                                           (Tropic.Mag.twoMark q5 q11)
                                                                                                         have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q11 q10 _ (@Tropic.spot_intro q5 _ 8 _ 17 rfl rfl)
                                                                                                           (@Tropic.Mag.leftMark q5 q11 q10 _ (@Tropic.Mag.rootMark q5 q11))) _ q48
                                                                                                         have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q11 _ (Tropic.Mag.ofOne _ _ _ q14)) _ q49
                                                                                                         have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 7 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                                           (@And.left _ _ (@gaps_d q2))) q9 _ q50 (@Tropic.checked q5 _ _ 17 rfl rfl)
                                                                                                         have q53 := fun (q1 : ¬Scale.Mod q3 (fare q2 p e)) => have q18 := (fun (q16 : Tropic.Good q5 false false
                                                                                                           (hintCast e * HPrime.log p)) => Tropic.Step.cmp_z q5 q10 q13 q7 q1 (@Tropic.Step.prod_left q5 _ _ q13
                                                                                                           (@Tropic.Op.divRow q5 _ q12) q16) :); have q23 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _ q20 _ _ q21 q22 q18 :);
                                                                                                           have q24 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) _ (@Tropic.Mag.ofUnit q5 _ q11 _
                                                                                                           (@Tropic.Mag.ofMul q5 _ _ _ q21 _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 1 q13 17 rfl rfl)
                                                                                                           (@Tropic.Op.divRow q5 _ q12) (@Tropic.Step.cmp_z q5 q10 q13 q7 q1))) :); have q25 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (Tropic.Mag.ofUnit _ _ q11 _ q15) _ q24 :); have q28 := (fun (q26 : Tropic.Good q5 false false (hintCast e)) =>
                                                                                                           Tropic.Step.cmp_z q5 q10 q13 q7 q1 (@Tropic.Step.prod_left q5 _ _ q13 (@Tropic.Op.divRow q5 _ q12)
                                                                                                           (@Tropic.Step.prod_left q5 _ _ _ q22 q26)) :); have q33 := (Tropic.Step.prod_nz q5 (hintCast e) (Tropic.Op.inv q5 q12)
                                                                                                           (hintCast e / q12) (Tropic.Op.divRow q5 (hintCast e) q12) q28 q32 :); have q34 := (Tropic.Mag.ofMul _ _ _ _ q19 _ _
                                                                                                           (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) (Tropic.Op.divRow q5 (hintCast e) q12) q33 :);
                                                                                                           have q35 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q34) :); have q38 := (fun (q36 : Tropic.Good q5 false false
                                                                                                           (HPrime.log p)) => Tropic.Step.cmp_z q5 q10 q13 q7 q1 (@Tropic.Step.prod_left q5 _ _ q13 (@Tropic.Op.divRow q5 _ q12)
                                                                                                           (@Tropic.Step.prod_right q5 _ _ _ q22 q36)) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q14 (@Tropic.Op.impApp _ _
                                                                                                           (@Settings.on_p q6 p) hp) q38 (@Tropic.Mag.rightMark q5 q11 q10 _ (@Tropic.Mag.rootMark q5 q11)) :);
                                                                                                           have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q11 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) q7 _ q14 he q33
                                                                                                           (@Tropic.Mag.rightMark q5 q11 q10 _ (@Tropic.Mag.rootMark q5 q11))) _ q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                                                                           (Tropic.Mag.plus _ _ _ _ q35 _ q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q42 q1 q9 _ q41 q43 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q51) :)
                                                                                                         exact Classical.byContradiction q53))
  exact (k.inverse _ inv.2 inv.1).relax (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toParams
                                             let q3 := q2.toSettings
                                             let q4 := Scale.v q3.u
                                             let q5 := Roof.fast (Settings.roof q3)
                                             let q6 := Scale.R.val (vol (slot z s x M) q5) - Scale.R.val (vol (slot z s (x + fare q2 p e) (Swatch.twist M p e)) q5)
                                             let q7 := 0 + q6
                                             have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                             let q11 := q7 - 0
                                             let q12 := max q11 0
                                             let q13 := Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)
                                             let q14 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q6) fun h => Tropic.Step.one q10) (Tropic.fork q10 2 (fun h => q12) fun h =>
                                                                                 q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Tropic.Step.zero q10) fun h => q7) (Tropic.fork q10 6 (fun h => q11) fun h =>
                                               Tropic.Op.sub q10 q12 q11)) }
                                             have q15 := Tropic.spot_intro q10 q14 4 (Tropic.Step.zero q10) 17 rfl rfl
                                             have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q10 q14 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q10 q14 5 q7 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                             have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q14 6 q11 17 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q10 q14 5 q7 17 rfl rfl) (Tropic.Op.subRow q10 q7 (Tropic.Step.zero q10))
                                             have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 7 _ 17 rfl rfl) q11 _ (Tropic.spot_intro q10 q14 6 q11 17 rfl rfl) q12 _
                                               (@Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _
                                               (@Tropic.spot_intro q10 q14 3 q13 17 rfl rfl) _ _ q15 q12 _ (@Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
                                             have q20 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                             have q21 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
                                             have q22 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 (Tropic.Step.of_zero _ _ false q21)
                                             have q23 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 17 4)) q22
                                             let q27 := Tropic.Step.two q10
                                             have q28 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _ (@Tropic.spot_intro q10 q14 3 q13 17 rfl rfl) _ _ q15 q12 _
                                               (Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
                                             have q29 := Tropic.Lin.ofGood _ _ false q12 false _ _ q15 rfl
                                             have q34 := @Iff.mp _ (¬Tropic.Cmp q10 q4 (Tropic.Step.one q10) q6) (@Iff.refl _) (twist_vol _ hs hp hx hm he)
                                             have q52 := Tropic.spot_intro q10 q14 1 (Tropic.Step.one q10) 17 rfl rfl
                                             have q55 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                             have q57 := fun (q1 : ¬AlmostLE q4 q7 0) => have q33 := (fun (q32 : ¬Tropic.Cmp q10 q4 (Tropic.Step.one q10) q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :);
                                               have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) :); have q37 := (fun (q26 : ¬Tropic.Cmp q10 q27 q12 q13) =>
                                               have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q14 3 q13 17 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q29
                                               (Tropic.Pack.spot (Nat.pow 17 3)) q30 :); (Tropic.Lin.finish q10 q14 false q12 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q10 q14 _ 17 rfl rfl) q35 :) :);
                                               have q40 := (fun (q25 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q38 := (Tropic.Op.maxComp q10 q11 (Tropic.Step.zero q10) q25 :); (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q37) q35 q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
                                               (@Tropic.spot_intro q10 q14 7 _ 17 rfl rfl) q41 :); have q47 := (fun (q44 : Tropic.Good q10 true true q13) => have q45 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q11
                                               (Tropic.Step.zero q10)) q44 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q45 :) :); have q49 := (fun (q8 : ¬Tropic.Promo q10 true q13 q6) =>
                                               have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q14 0 q6 17 rfl rfl) q8 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q24
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q42 :); (Tropic.Lin.finish q10 q14 true q13 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q10 _ 3 q13 17 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 0)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q43) 0 (@Tropic.checked q10 q14 _ 17 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _
                                               (Classical.byContradiction q49) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _
                                               (Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q10 q4) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
                                               (@Tropic.Mag.plus q10 q14 q4 _ (@Tropic.Mag.weak q10 q14 q4 q27 q12 _ (Tropic.spot_intro q10 q14 2 q12 17 rfl rfl) q13 _ (Tropic.spot_intro q10 q14 3 q13 17 rfl rfl)
                                               (Classical.byContradiction q37) q35 (@Tropic.Mag.twoMark q10 q4)) _ (@Tropic.Mag.weak q10 q14 q4 q27 q13 _ (Tropic.spot_intro q10 q14 3 q13 17 rfl rfl) q6 _
                                               (Tropic.spot_intro q10 q14 0 q6 17 rfl rfl) q50 q51 (@Tropic.Mag.twoMark q10 q4))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q14 0 q6 17 rfl rfl) _ _ q52 q34
                                               (Tropic.Step.cmp_link _ q27 _ _ q50 q51) _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
                                             exact Classical.byContradiction q57))

theorem slot_twist (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M)
    (h : x + z.fare p e =ₐ[z.u.v] y) :
    (z.slot s x M).Budget z.u (z.slot s y (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  simpa only [Hom.id_comp,zero_add] using
    (z.slot_width hs (x := x+z.fare p e) (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              let q3 := q2.toSettings
                                              let q4 := q3.u
                                              let q5 := x + fare q2 p e
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Step.two q7
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) (Tropic.Step.one q7)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                              have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q7) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                              have q12 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q5) (Tropic.fork q7 2 (fun h => q5 - y) fun h => y) }) 2
                                                (q5 - y) 7 rfl rfl
                                              have q13 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q5) (Tropic.fork q7 2 (fun h => q5 - y) fun h =>
                                                y) }) 3 y 7 rfl rfl
                                              have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q5) (Tropic.fork q7 2 (fun h => q5 - y) fun h =>
                                                y) }) 1 q5 7 rfl rfl
                                              have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q7 q5 y)
                                              have q16 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                              have q25 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q5) (Tropic.fork q7 2 (fun h => q5 - y) fun h => y) }) 0
                                                (Tropic.Step.one q7) 7 rfl rfl
                                              have q26 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q4) (Tropic.Step.one q7) (q5 - y)) (@Iff.refl _) h
                                              have q29 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q5) (Tropic.fork q7 2 (fun h => q5 - y) fun h => y) })
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                              have q31 := fun (q1 : ¬Scale.Mod q4 q5) => have q20 := (fun (q17 : Tropic.Cmp q7 q8 q5 y) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ y _ q13 _ _
                                                (@Tropic.spot_intro q7 _ 0 _ 7 rfl rfl) hy (@Tropic.Step.cmp_link q7 q8 q5 y q17 (@Tropic.Step.cmp_z q7 _ q5 _ q1)) (@Tropic.Mag.rootMark q7 _)) _
                                                (@Tropic.Mag.weak q7 _ _ q8 q5 _ q14 y _ q13 q17 (@Tropic.Step.cmp_z q7 _ q5 _ q1) (@Tropic.Mag.twoMark q7 _)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (@Tropic.spot_intro q7 _ 0 _ 7 rfl rfl) _ _ q14 q1 q10 _ q18 (@Tropic.checked q7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q11 : ¬Tropic.Cmp q7 q8 q5 (q5 - y)) =>
                                                have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q20) (Tropic.Pack.spot (Nat.pow 7 2))
                                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q11) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0
                                                (@Tropic.checked q7 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q7 _ q5 _ q1) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (@Tropic.Step.cmp_z q7 _ q5 _ q1) :);
                                                have q27 := (Tropic.Mag.strong _ _ (Scale.v q4) _ _ _ q12 _ _ q25 q26 q24 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q7 _ _ q8 q5 _ q14 _ _ q12
                                                (Classical.byContradiction q23) (@Tropic.Step.cmp_z q7 _ q5 _ q1) (@Tropic.Mag.twoMark q7 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q14 q1 q10 _ q28 q29 :);
                                                (Tropic.Mag.finish _ _ q30 :)
                                              exact Classical.byContradiction q31)) hy
      (hm.twist p (e := e) (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                let q3 := Params.d q2
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.two q5
                                let q7 := q2.toSettings
                                let q8 := Tropic.Step.one q5
                                have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                let q12 := Scale.v q3
                                let q13 : (Hy ℝ) := hnatCast q7.n
                                have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q18 := Tropic.Op.inv q5 2
                                have q19 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                                let q20 := hintCast e * HPrime.log p
                                let q21 := q20 / q13
                                let q22 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => hintCast e / q13) (Tropic.fork q5 2 (fun h => hintCast e)
                                                                   fun h => Tropic.Op.inv q5 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => HPrime.log p) fun h => q20) (Tropic.fork q5 6 (fun h => q21) fun h => x + fare q2 p e - y)))
                                                                   (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => 1 / 2) fun h => q18) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) fun h => x))
                                  (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => x + fare q2 p e) fun h => y) (Tropic.fork q5 14 (fun h => q12) fun h => Tropic.Step.cost q5 q12))) }
                                have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 8 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q18 19 rfl rfl) _ _ q19
                                have q24 := Tropic.spot_intro q5 q22 4 (HPrime.log p) 19 rfl rfl
                                have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q22 10 _ 19 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q22 8 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5 (1 / 2) (HPrime.log p))
                                have q26 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                have q27 := Tropic.spot_intro q5 q22 10 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                have q30 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                have q32 := fun (q16 : ¬Tropic.Promo q5 true q18 (HPrime.log p)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q16)
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q27 q28) :);
                                  (Tropic.Lin.finish q5 q22 true q18 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q5 _ 9 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))
                                     (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q30) :)
                                have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                have q36 := fun (q34 : Tropic.Good q5 false false q18) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.of_zero _ _ true q34)
                                have q38 := Tropic.spot_intro q5 q22 2 (hintCast e) 19 rfl rfl
                                have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.sharp) q13 (hnatCast q7.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                                have q46 := fun (q43 : Tropic.Good q5 false false (Tropic.Op.inv q5 q13)) => have q45 := (Iff.mp (@Tropic.Step.inv_good q5 q13 _ rfl _ _) q43 :); (Tropic.Step.cmp_z _ _ _ _ q44 q45 :)
                                have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 x _ (@Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) _ _
                                  (@Tropic.spot_intro q5 q22 12 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) y _ (@Tropic.spot_intro q5 q22 13 y 19 rfl rfl) _ _
                                  (@Tropic.spot_intro q5 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ y))
                                have q56 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rscale q5 q22 q18 _ (Tropic.spot_intro q5 q22 9 q18 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) 2 1 q30) _
                                  (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rzTimes q5 q22 _ q23 2) _ (@Tropic.Lin.rzTimes q5 q22 _ q25 2)))
                                have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (@Tropic.Lin.ofGood q5 q22 _ q8 _ _ _ q27 q28) 2
                                have q61 := fun (q55 : ¬Tropic.Cmp q5 q6 q8 (HPrime.log p)) => have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q55) 2 :);
                                  have q59 := (Tropic.Lin.plus _ _ _ _ _ q56 _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q58) :);
                                  (Tropic.Lin.finish q5 q22 true q8 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                     (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2)
                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) 2))) q59 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                                have q62 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q12 (Scale.v q7.u))
                                have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q24 (Classical.byContradiction q61) q10 q62
                                have q67 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.u) q12 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                have q68 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q22 14 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q67) q62
                                have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q12 _ (@Tropic.spot_intro q5 q22 15 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) _ q68
                                have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q69
                                have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 14 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q10 _ q70
                                  (@Tropic.checked q5 q22 _ 19 rfl rfl)
                                have q91 := Tropic.spot_intro q5 q22 1 (hintCast e / q13) 19 rfl rfl
                                have q92 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
                                have q94 := fun (q1 : ¬Scale.Mod q3 (load q2 e)) => have q15 := (fun (q11 : Tropic.Good q5 false false (hintCast e)) => Tropic.Step.cmp_z q5 q12 (hintCast e / q13) q8 q1 (@Tropic.Step.prod_left q5 _ _ _
                                  (@Tropic.Op.divRow q5 _ _) q11) :); have q37 := (Tropic.Step.prod_nz q5 (hintCast e) (HPrime.log p) q20 rfl q15 (Tropic.Step.cmp_link _ q6 _ _ q33 q36) :);
                                  have q39 := (Tropic.Mag.ofMul _ _ _ _ q38 _ _ q24 _ _ (Tropic.spot_intro q5 q22 5 q20 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20) q37 :); have q40 := (Tropic.Mag.ofUnit _ _ q12 _
                                  (Tropic.Mag.negUnit _ _ _ q39) :); have q41 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl)
                                  (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                                  (@Tropic.spot_intro q5 _ 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q41 _ q40) :); have q47 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q5 q20 q13) q37 q46 :);
                                  have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q22 5 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl)
                                  (Tropic.Op.divRow q5 q20 q13) q47 :); have q49 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q48) :); have q73 := (fun (q52 : Tropic.Cmp q5 q6 q21 x) => have q53 := (Tropic.Mag.plus _ _ _ _
                                  (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13)
                                  (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _ (@Tropic.Mag.weak q5 q22 _ _ x _ (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) hx
                                  (@Tropic.Step.cmp_link q5 q6 q21 x q52 q47) (@Tropic.Mag.rightMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _
                                  (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q53 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 _ q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) x _
                                  (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q52 q47 (@Tropic.Mag.twoMark q5 _)) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _
                                  (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q48))) _ q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _
                                  (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q54 _ q65) (@Tropic.checked q5 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :) :);
                                  have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q51) (Tropic.Pack.spot
                                  (Nat.pow 19 11)) q74 :); have q82 := (fun (q76 : Tropic.Cmp q5 q6 q21 y) => have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _
                                  (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _ (@Tropic.Mag.weak q5 q22 _ _ y _
                                  (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) hy (@Tropic.Step.cmp_link q5 q6 q21 y q76 q47) (@Tropic.Mag.rightMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) :);
                                  have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ q78 _
                                  (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q48))) _
                                  (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) y _ (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q76 q47 q62) _ q63)) :);
                                  have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) q1 q10 _ q79 (@Tropic.checked q5 q22 _ 19 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q71) :) :); have q83 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q82 :); have q87 := (fun
                                  (q50 : ¬Tropic.Cmp q5 q6 q21 (x + fare q2 p e - y)) => have q84 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) q50 :); have q85 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q84 :); (Tropic.Lin.finish q5 q22 false q21 true (Tropic.Pack.spot (Nat.pow 19 6))
                                  (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot
                                  (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q75 _ q85) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) q47 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q47 :);
                                  have q89 := (Tropic.Mag.strong _ _ q12 _ _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q88 :);
                                  have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q89) _ (@Tropic.Mag.plus q5 q22 q12 _ (@Tropic.Mag.weak q5 q22 q12 q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) _ _
                                  (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (Classical.byContradiction q87) q47 (@Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 q22 q12 q6 q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q24
                                  (Classical.byContradiction q61) q10 (@Tropic.Mag.twoMark q5 q12))) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q91 q1 q10 _
                                  (Tropic.Mag.plus _ _ _ _ q42 _ q90) q92 :); (Tropic.Mag.finish _ _ q93 :)
                                exact Classical.byContradiction q94))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := z.toParams
                                                                            let q3 := q2.toSettings
                                                                            let q4 := Scale.v q3.u
                                                                            let q5 := x + fare q2 p e
                                                                            let q6 := q5 - y
                                                                            let q7 := max q6 0
                                                                            have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                            let q10 := Tropic.Step.one q9
                                                                            have q11 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1
                                                                                                                  (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h =>
                                                                              q6) fun h => q10)) }) 0 (Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) 7 rfl rfl
                                                                            have q12 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1
                                                                                                                  (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h =>
                                                                              q6) fun h => q10)) }) 1 (Tropic.Step.zero q9) 7 rfl rfl
                                                                            have q13 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1
                                                                                                                  (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h =>
                                                                              q6) fun h => q10)) }) 2 q7 7 rfl rfl
                                                                            have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q9 q7 (Tropic.Step.zero q9))
                                                                            have q15 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                            let q17 := Tropic.Step.two q9
                                                                            have q18 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 7 rfl rfl) q6 _
                                                                              (@Tropic.spot_intro q9 _ 4 q6 7 rfl rfl) q7 _ q13 (@Tropic.Op.subRow q9 q7 q6)))
                                                                            have q22 := @Iff.mp _ (¬Tropic.Cmp q9 q17 (Scale.v q3.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                            have q23 := Tropic.Step.cmp_link q9 (Scale.v q3.sharp) (Scale.v q3.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                            have q27 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1
                                                                                                                  (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h =>
                                                                              q6) fun h => q10)) }) 4 q6 7 rfl rfl
                                                                            have q28 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1
                                                                                                                  (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h =>
                                                                              q6) fun h => q10)) }) 3 (Tropic.Op.sub q9 q7 q6) 7 rfl rfl
                                                                            have q36 := fun (q1 : ¬AlmostLE q4 q5 y) => have q21 := (fun (q20 : ¬Tropic.Cmp q9 q4 q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                              have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q23 :); have q26 := (fun (q19 : Tropic.Cmp q9 q17 q7 q6) =>
                                                                              have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 4 q6 7 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 q10 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
                                                                              (Tropic.Step.cmp_link _ _ _ _ q19 q24) _ (@Tropic.Mag.plus q9 _ q4 _ (@Tropic.Mag.weak q9 _ q4 q4 q10 _ (@Tropic.spot_intro q9 _ 5 q10 7 rfl rfl) q7 _ q13
                                                                              (Classical.byContradiction q21) q23 (@Tropic.Mag.rootMark q9 q4)) _ (@Tropic.Mag.weak q9 _ q4 q17 q7 _ q13 q6 _ (@Tropic.spot_intro q9 _ 4 q6 7 rfl rfl) q19 q24
                                                                              (@Tropic.Mag.twoMark q9 q4))) (@Tropic.checked q9 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q31 := (fun (q16 : ¬Tropic.Cmp q9 q17 q7
                                                                              (Tropic.Op.sub q9 q7 q6)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q26)
                                                                              (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q16) :); (Tropic.Lin.finish q9
                                                                              ({ base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)) (Tropic.fork q9 1 (fun h => Tropic.Step.zero q9)
                                                                                   fun h => q7)) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q7 q6) (Tropic.fork q9 4 (fun h => q6) fun h => q10)) }) false q7 false (Tropic.Pack.spot
                                                                              (Nat.pow 7 2)) q13 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q18 _ q29) 0 (@Tropic.checked q9 _ _ 7 rfl rfl) q24 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                                                              (Classical.byContradiction q31) q24 :); have q33 := (Tropic.Op.maxComp q9 q6 (Tropic.Step.zero q9) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                              (Nat.pow 7 1)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q11 q33) :);
                                                                              (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q34) 0 (@Tropic.checked q9 _ _ 7 rfl rfl) q24 :)
                                                                            exact Classical.byContradiction q36))).comp
      (z.twist_exact hs hp hx hm (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := q2.toSettings
                                      let q4 := q3.u
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.two q6
                                      let q8 := Tropic.Step.one q6
                                      have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q3.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                      have q10 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                      let q12 := Scale.v q4
                                      let q13 : (Hy ℝ) := hnatCast q3.n
                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q18 := Tropic.Op.inv q6 2
                                      have q19 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q8 2) (Tropic.Op.oneRow q6)
                                      let q20 := hintCast e * HPrime.log p
                                      let q21 := q20 / q13
                                      let q22 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => hintCast e / q13) fun h => hintCast e))
                                                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 q13) fun h => HPrime.log p) (Tropic.fork q6 5 (fun h => q20) fun h => q21))) (Tropic.fork q6 9
                                        (Tropic.fork q6 7 (fun h => x + fare q2 p e - y) (Tropic.fork q6 8 (fun h => 1 / 2) fun h => q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) fun h => x)
                                        (Tropic.fork q6 12 (fun h => x + fare q2 p e) fun h => y))) }
                                      have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q22 8 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 9 q18 19 rfl rfl) _ _ q19
                                      have q24 := Tropic.spot_intro q6 q22 4 (HPrime.log p) 19 rfl rfl
                                      have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q22 10 _ 19 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q6 q22 8 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q6 (1 / 2) (HPrime.log p))
                                      have q26 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                      have q27 := Tropic.spot_intro q6 q22 10 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                      have q28 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                      have q30 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                      have q32 := fun (q16 : ¬Tropic.Promo q6 true q18 (HPrime.log p)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q16)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q27 q28) :);
                                        (Tropic.Lin.finish q6 q22 true q18 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q6 _ 9 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                           (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q30) :)
                                      have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                      have q36 := fun (q34 : Tropic.Good q6 false false q18) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.of_zero _ _ true q34)
                                      have q38 := Tropic.spot_intro q6 q22 2 (hintCast e) 19 rfl rfl
                                      have q44 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.sharp) q13 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                      have q46 := fun (q43 : Tropic.Good q6 false false (Tropic.Op.inv q6 q13)) => have q45 := (Iff.mp (@Tropic.Step.inv_good q6 q13 _ rfl _ _) q43 :); (Tropic.Step.cmp_z _ _ _ _ q44 q45 :)
                                      have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 x _ (@Tropic.spot_intro q6 q22 11 x 19 rfl rfl) q21 _ (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 7 _ 19 rfl rfl) y _ (@Tropic.spot_intro q6 q22 13 y 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ y))
                                      have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl)
                                      have q55 := Tropic.Mag.ofUnit _ _ q12 _ q53
                                      have q59 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rscale q6 q22 q18 _ (Tropic.spot_intro q6 q22 9 q18 19 rfl rfl) q8 _
                                        (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) 2 1 q30) _ (@Tropic.Lin.rzPlus q6 q22 _ (@Tropic.Lin.rzTimes q6 q22 _ q23 2) _ (@Tropic.Lin.rzTimes q6 q22 _ q25 2)))
                                      have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (@Tropic.Lin.ofGood q6 q22 _ q8 _ _ _ q27 q28) 2
                                      have q64 := fun (q58 : ¬Tropic.Cmp q6 q7 q8 (HPrime.log p)) => have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q58) 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q61) :);
                                        (Tropic.Lin.finish q6 q22 true q8 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) 2))) q62 0 (@Tropic.checked q6 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q6) :)
                                      have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ q24 (Classical.byContradiction q64) q10 (Tropic.Mag.twoMark q6 q12)
                                      have q85 := Tropic.spot_intro q6 q22 1 (hintCast e / q13) 19 rfl rfl
                                      have q86 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
                                      have q88 := fun (q1 : ¬Scale.Mod q4 (load q2 e)) => have q15 := (fun (q11 : Tropic.Good q6 false false (hintCast e)) => Tropic.Step.cmp_z q6 q12 (hintCast e / q13) q8 q1 (@Tropic.Step.prod_left q6 _ _ _
                                        (@Tropic.Op.divRow q6 _ _) q11) :); have q37 := (Tropic.Step.prod_nz q6 (hintCast e) (HPrime.log p) q20 rfl q15 (Tropic.Step.cmp_link _ q7 _ _ q33 q36) :);
                                        have q39 := (Tropic.Mag.ofMul _ _ _ _ q38 _ _ q24 _ _ (Tropic.spot_intro q6 q22 5 q20 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20) q37 :); have q40 := (Tropic.Mag.ofUnit _ _ q12 _
                                        (Tropic.Mag.negUnit _ _ _ q39) :); have q41 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.ofMul q6 q22 _ _ q38 _ _ (@Tropic.spot_intro q6 q22 3 _ 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q22 1 _ 19 rfl rfl) (@Tropic.Op.divRow q6 _ q13) (@Tropic.Step.cmp_z q6 q12 _ q8 q1)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
                                        (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q41 _ q40) :); have q47 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q6 q20 q13) q37 q46 :);
                                        have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q22 5 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl)
                                        (Tropic.Op.divRow q6 q20 q13) q47 :); have q49 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q48) :); have q69 := (fun (q52 : Tropic.Cmp q6 q7 q21 x) =>
                                        have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 11 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) hx (Tropic.Step.cmp_link _ _ _ _ q52 q47)
                                        (Tropic.Mag.rootMark q6 q12) :); have q56 := (Tropic.Mag.plus _ _ _ _ q41 _ q54 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q22 11 x 19 rfl rfl) q52 q47 (Tropic.Mag.twoMark q6 q12) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 q12 _ q40 _ q49) _
                                        (Tropic.Mag.plus _ _ _ _ q57 _ q65) :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) _ q66 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 1 _ 19 rfl rfl) q1 q10 _ q67 (@Tropic.checked q6 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
                                        have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q22 11 x 19 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q51)
                                        (Tropic.Pack.spot (Nat.pow 19 11)) q70 :); have q76 := (fun (q72 : Tropic.Cmp q6 q7 q21 y) => have q73 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q6 q22 q12 _ q41 _
                                        (@Tropic.Mag.weak q6 q22 q12 q12 y _ (Tropic.spot_intro q6 q22 13 y 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) hy (@Tropic.Step.cmp_link q6 q7 q21 y q72 q47)
                                        (Tropic.Mag.rootMark q6 q12))) :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.plus q6 q22 q12 _ (@Tropic.Mag.plus q6 q22 q12 _ q40 _ q49) _ (@Tropic.Mag.plus q6 q22 q12 _
                                        (@Tropic.Mag.weak q6 q22 q12 q7 q21 _ (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl) y _ (Tropic.spot_intro q6 q22 13 y 19 rfl rfl) q72 q47 (Tropic.Mag.twoMark q6 q12)) _ q65)) :);
                                        have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 1 _ 19 rfl rfl) q1 q10 _ q74 (@Tropic.checked q6 q22 _ 19 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 13 y 19 rfl rfl) q76 :); have q81 := (fun (q50 : ¬Tropic.Cmp q6 q7 q21
                                        (x + fare q2 p e - y)) => have q78 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q6 q22 7 _ 19 rfl rfl) q50 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 19 13))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q78 :); (Tropic.Lin.finish q6 q22 false q21 true (Tropic.Pack.spot (Nat.pow 19 6))
                                        (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                        (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 13)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q79) 0 (@Tropic.checked q6 q22 _ 19 rfl rfl) q47 :) :); have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q47 :);
                                        have q83 := (Tropic.Mag.strong _ _ q12 _ _ _ (@Tropic.spot_intro q6 q22 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q82 :);
                                        have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q83) _ (@Tropic.Mag.plus q6 q22 q12 _ (@Tropic.Mag.weak q6 q22 q12 q7 q21 _ (Tropic.spot_intro q6 q22 6 q21 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q22 7 _ 19 rfl rfl) (Classical.byContradiction q81) q47 (Tropic.Mag.twoMark q6 q12)) _ q65) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 0 q8 19 rfl rfl) _ _ q85 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q42 _ q84) q86 :); (Tropic.Mag.finish _ _ q87 :)
                                      exact Classical.byContradiction q88)))

theorem slot_twist_back (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M)
    (h : x + z.fare p e =ₐ[z.u.v] y) :
    (z.slot s y (M.twist p e)).Budget z.u (z.slot s x M)
      (z.ver s (z.powMat p (-e))) 0 := by
  have k := z.slot_twist (e := -e) hs hp hy hx
    (hm.twist p (e := e) (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              let q3 := Params.d q2
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.two q5
                              let q7 := q2.toSettings
                              let q8 := Tropic.Step.one q5
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                              let q12 := Scale.v q3
                              let q13 : (Hy ℝ) := hnatCast q7.n
                              have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q18 := Tropic.Op.inv q5 2
                              have q19 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                              let q20 := hintCast e * HPrime.log p
                              let q21 := q20 / q13
                              let q22 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => hintCast e / q13) (Tropic.fork q5 2 (fun h => hintCast e)
                                                                 fun h => Tropic.Op.inv q5 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => HPrime.log p) fun h => q20) (Tropic.fork q5 6 (fun h => q21) fun h => x + fare q2 p e - y)))
                                                                 (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => 1 / 2) fun h => q18) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) fun h => x))
                                (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => x + fare q2 p e) fun h => y) (Tropic.fork q5 14 (fun h => q12) fun h => Tropic.Step.cost q5 q12))) }
                              have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 8 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 9 q18 19 rfl rfl) _ _ q19
                              have q24 := Tropic.spot_intro q5 q22 4 (HPrime.log p) 19 rfl rfl
                              have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q22 10 _ 19 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q22 8 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5 (1 / 2) (HPrime.log p))
                              have q26 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                              have q27 := Tropic.spot_intro q5 q22 10 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                              have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                              have q30 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                              have q32 := fun (q16 : ¬Tropic.Promo q5 true q18 (HPrime.log p)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q16)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q27 q28) :);
                                (Tropic.Lin.finish q5 q22 true q18 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q5 _ 9 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q30) :)
                              have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                              have q36 := fun (q34 : Tropic.Good q5 false false q18) => Tropic.Op.scalePos _ _ _ _ q30 (Tropic.Step.of_zero _ _ true q34)
                              have q38 := Tropic.spot_intro q5 q22 2 (hintCast e) 19 rfl rfl
                              have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.sharp) q13 (hnatCast q7.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                              have q46 := fun (q43 : Tropic.Good q5 false false (Tropic.Op.inv q5 q13)) => have q45 := (Iff.mp (@Tropic.Step.inv_good q5 q13 _ rfl _ _) q43 :); (Tropic.Step.cmp_z _ _ _ _ q44 q45 :)
                              have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 x _ (@Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) _ _
                                (@Tropic.spot_intro q5 q22 12 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) y _ (@Tropic.spot_intro q5 q22 13 y 19 rfl rfl) _ _
                                (@Tropic.spot_intro q5 q22 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ y))
                              have q56 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rscale q5 q22 q18 _ (Tropic.spot_intro q5 q22 9 q18 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) 2 1 q30) _
                                (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.rzTimes q5 q22 _ q23 2) _ (@Tropic.Lin.rzTimes q5 q22 _ q25 2)))
                              have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (@Tropic.Lin.ofGood q5 q22 _ q8 _ _ _ q27 q28) 2
                              have q61 := fun (q55 : ¬Tropic.Cmp q5 q6 q8 (HPrime.log p)) => have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q55) 2 :);
                                have q59 := (Tropic.Lin.plus _ _ _ _ _ q56 _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q58) :);
                                (Tropic.Lin.finish q5 q22 true q8 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1)
                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 19 10))) 2))) q59 0 (@Tropic.checked q5 q22 _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                              have q62 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q12 (Scale.v q7.u))
                              have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q24 (Classical.byContradiction q61) q10 q62
                              have q67 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.u) q12 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                              have q68 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q22 14 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q67) q62
                              have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q12 _ (@Tropic.spot_intro q5 q22 15 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) _ q68
                              have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q69
                              have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 14 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q10 _ q70
                                (@Tropic.checked q5 q22 _ 19 rfl rfl)
                              have q91 := Tropic.spot_intro q5 q22 1 (hintCast e / q13) 19 rfl rfl
                              have q92 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
                              have q94 := fun (q1 : ¬Scale.Mod q3 (load q2 e)) => have q15 := (fun (q11 : Tropic.Good q5 false false (hintCast e)) => Tropic.Step.cmp_z q5 q12 (hintCast e / q13) q8 q1 (@Tropic.Step.prod_left q5 _ _ _
                                (@Tropic.Op.divRow q5 _ _) q11) :); have q37 := (Tropic.Step.prod_nz q5 (hintCast e) (HPrime.log p) q20 rfl q15 (Tropic.Step.cmp_link _ q6 _ _ q33 q36) :);
                                have q39 := (Tropic.Mag.ofMul _ _ _ _ q38 _ _ q24 _ _ (Tropic.spot_intro q5 q22 5 q20 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20) q37 :); have q40 := (Tropic.Mag.ofUnit _ _ q12 _
                                (Tropic.Mag.negUnit _ _ _ q39) :); have q41 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl)
                                (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 19 rfl rfl))) _
                                (Tropic.Mag.plus _ _ _ _ q41 _ q40) :); have q47 := (Tropic.Step.prod_nz _ q20 _ q21 (Tropic.Op.divRow q5 q20 q13) q37 q46 :); have q48 := (Tropic.Mag.ofMul _ _ _ _
                                (Tropic.spot_intro q5 q22 5 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) (Tropic.Op.divRow q5 q20 q13) q47 :);
                                have q49 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q48) :); have q73 := (fun (q52 : Tropic.Cmp q5 q6 q21 x) => have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _
                                (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _
                                (@Tropic.Mag.weak q5 q22 _ _ x _ (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) hx (@Tropic.Step.cmp_link q5 q6 q21 x q52 q47) (@Tropic.Mag.rightMark q5 _ q12 _
                                (@Tropic.Mag.rootMark q5 _))) :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q53 :);
                                have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 _ q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) x _ (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q52 q47
                                (@Tropic.Mag.twoMark q5 _)) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.ofUnit q5 q22 _ _
                                (Tropic.Mag.negUnit _ _ _ q48))) _ q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) q1 q10 _
                                (Tropic.Mag.plus _ _ _ _ q54 _ q65) (@Tropic.checked q5 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                (Tropic.spot_intro q5 q22 11 x 19 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q51) (Tropic.Pack.spot (Nat.pow 19 11)) q74 :); have q82 := (fun
                                (q76 : Tropic.Cmp q5 q6 q21 y) => have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofMul q5 q22 _ _ q38 _ _ (@Tropic.spot_intro q5 q22 3 _ 19 rfl rfl) _ _
                                (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _ (@Tropic.Mag.weak q5 q22 _ _ y _ (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q8 _
                                (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) hy (@Tropic.Step.cmp_link q5 q6 q21 y q76 q47) (@Tropic.Mag.rightMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) :); have q78 := (Tropic.Mag.plus _ _ _ _
                                (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl))) _ q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ q78 _ (@Tropic.Mag.plus q5 q22 _ _
                                (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q39)) _ (@Tropic.Mag.ofUnit q5 q22 _ _ (Tropic.Mag.negUnit _ _ _ q48))) _ (@Tropic.Mag.plus q5 q22 _ _
                                (@Tropic.Mag.weak q5 q22 _ q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) y _ (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q76 q47 q62) _ q63)) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 1 _ 19 rfl rfl) q1 q10 _ q79 (@Tropic.checked q5 q22 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                                (Tropic.Mag.joinOut _ _ _ _ q80 q71) :) :); have q83 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 13 y 19 rfl rfl) q82 :); have q87 := (fun (q50 : ¬Tropic.Cmp q5 q6 q21
                                (x + fare q2 p e - y)) => have q84 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) q50 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 13))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q84 :); (Tropic.Lin.finish q5 q22 false q21 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))
                                (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q85) 0
                                (@Tropic.checked q5 q22 _ 19 rfl rfl) q47 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q47 :); have q89 := (Tropic.Mag.strong _ _ q12 _ _ _
                                (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q88 :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q89) _
                                (@Tropic.Mag.plus q5 q22 q12 _ (@Tropic.Mag.weak q5 q22 q12 q6 q21 _ (Tropic.spot_intro q5 q22 6 q21 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 7 _ 19 rfl rfl) (Classical.byContradiction q87) q47
                                (@Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 q22 q12 q6 q8 _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q24 (Classical.byContradiction q61) q10 (@Tropic.Mag.twoMark q5 q12))) :);
                                have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 q8 19 rfl rfl) _ _ q91 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q42 _ q90) q92 :); (Tropic.Mag.finish _ _ q93 :)
                              exact Classical.byContradiction q94))) (by rw [z.fare_neg_exp]; (set_option backward.isDefEq.respectTransparency false in
                                                                                               let q2 := z.toParams
                                                                                               let q3 := q2.toSettings
                                                                                               let q4 := Scale.v q3.u
                                                                                               let q5 := fare q2 p e
                                                                                               let q6 := y + -q5
                                                                                               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                               let q10 := q6 - x
                                                                                               let q11 := Tropic.Step.one q9
                                                                                               have q12 := Tropic.spot_intro q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                     (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                     hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) 3 (-q5) 19 rfl rfl
                                                                                               have q13 := Tropic.spot_intro q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                     (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                     hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) 4
                                                                                                 (hintCast e * HPrime.log p / hnatCast q3.n) 19 rfl rfl
                                                                                               have q14 := Tropic.spot_intro q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                     (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                     hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) 5
                                                                                                 (Tropic.Step.zero q9) 19 rfl rfl
                                                                                               have q15 := Tropic.Op.negRow q9 (hintCast e * HPrime.log p / hnatCast q3.n)
                                                                                               have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                                                                               have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 _ 6 y 19 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q9 _ 7 q6 19 rfl rfl) rfl
                                                                                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ x _ (@Tropic.spot_intro q9 _ 8 x 19 rfl rfl) _ _ q13 _ _
                                                                                                 (@Tropic.spot_intro q9 _ 9 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ _ _
                                                                                                 (@Tropic.spot_intro q9 _ 0 _ 19 rfl rfl) y _ (@Tropic.spot_intro q9 _ 6 y 19 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 9 _ 19 rfl rfl)
                                                                                                 (@Tropic.Op.subRow q9 _ y)))
                                                                                               have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q10 _ (@Tropic.spot_intro q9 _ 2 q10 19 rfl rfl) x _
                                                                                                 (@Tropic.spot_intro q9 _ 8 x 19 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 7 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 x))) _ q18
                                                                                               have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ q19
                                                                                               have q21 := Tropic.spot_intro q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                     (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                     hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) 0 (x + q5 - y) 19 rfl rfl
                                                                                               have q26 := @Iff.mp _ (¬Tropic.Cmp q9 (Tropic.Step.two q9) (Scale.v q3.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                               have q27 := Tropic.Step.cmp_link q9 (Scale.v q3.sharp) (Scale.v q3.G) q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3)))
                                                                                                 (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                                               have q32 := Tropic.spot_intro q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                     (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                     hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) 1 q11 19 rfl rfl
                                                                                               have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q11 (x + q5 - y)) (@Iff.refl _) h
                                                                                               have q35 := Tropic.checked q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                                  (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                                  hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                                               have q37 := fun (q1 : ¬AlmostEq q4 q6 x) => have q25 := (fun (q24 : ¬Tropic.Cmp q9 q4 q11 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                                                 have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q27 :); have q30 := (fun (q7 : ¬Tropic.Cmp q9
                                                                                                 (Tropic.Step.two q9) q10 (x + q5 - y)) => have q22 := (Tropic.Lin.plus q9
                                                                                                 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11) (Tropic.fork q9 2 (fun h => q10)
                                                                                                      (Tropic.fork q9 3 (fun h => -q5) fun h => hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h =>
                                                                                                 Tropic.Step.zero q9) fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) false q10
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 19 0))
                                                                                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q7) :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q20) _ q22 :);
                                                                                                 (Tropic.Lin.finish q9 ({ base := 19, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + q5 - y) fun h => q11)
                                                                                                                            (Tropic.fork q9 2 (fun h => q10) (Tropic.fork q9 3 (fun h => -q5) fun h =>
                                                                                                                            hintCast e * HPrime.log p / hnatCast q3.n))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Tropic.Step.zero q9)
                                                                                                 fun h => y) (Tropic.fork q9 7 (fun h => q6) (Tropic.fork q9 8 (fun h => x) fun h => x + q5))) }) false q10 true (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 2)) (@Tropic.spot_intro q9 _ 2 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 9)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 0)))) q23 0
                                                                                                 (@Tropic.checked q9 _ _ 19 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q28 :);
                                                                                                 have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q4 q4 q11 _ q32 q10 _ (@Tropic.spot_intro q9 _ 2 q10 19 rfl rfl)
                                                                                                 (Classical.byContradiction q25) q27 (@Tropic.Mag.rootMark q9 q4)) _ (@Tropic.Mag.weak q9 _ q4 _ q10 _
                                                                                                 (@Tropic.spot_intro q9 _ 2 q10 19 rfl rfl) _ _ q21 (Classical.byContradiction q30) q28 (@Tropic.Mag.twoMark q9 q4)) :);
                                                                                                 have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q32 q33 q31 _ q34 q35 :); (Tropic.Mag.finish _ _ q36 :)
                                                                                               exact Classical.byContradiction q37))
  rwa [← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k

end Station
end OAI.NumberTheory.RankCircuits.Square
